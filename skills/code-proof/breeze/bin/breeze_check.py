#!/usr/bin/env -S uv run --offline --no-python-downloads --script
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

# /// script
# requires-python = "==3.13.*"
# dependencies = []
# ///

"""Check a breeze-lane run's `Verify.lean` (or `Verify_<sem>.lean`) and print a one-line verdict.

The verdict is never read from text the agent's file could have shaped. The
checker compiles the file and the frozen region separately. A trusted Lean
program, `BreezeAudit.lean`, reads the compiled modules, not the agent's text
output.

Gates, in order; the first failure decides:

1. **form**: a `namespace`, an `Encoding` then a `Specification` section, and
   exactly one verdict theorem named `<x>_ok` or `<x>_not_ok`. The frozen
   region (below) defines `prog` and `spec` once, at the top level of that
   namespace.
2. **frozen**: the last `frozen: <sha256>` line of the file's ledger (`LEDGER.md`
   beside `Verify.lean`, `LEDGER_<sem>.md` beside `Verify_<sem>.lean`) equals
   `breeze-freeze`: the hash of everything from the top of the file
   to the end of the Specification section (the imports, the encoding and the
   spec). Missing is a failure: the freeze comes before the first attempt.
3. **compile**: only after the form and freeze pass, resolve the trusted Lean
   package and build the library for the selected semantics. Run `lake env lean`
   on a copy of the file in a temporary directory. The file's code runs while
   it compiles; the checker relies on the harness's sandbox for that. After
   that code stops, compile the frozen region in a separate temporary directory.
   Both compilations must exit 0 with no errors.
4. **audit** (`BreezeAudit.lean`, in its own process): replays every constant of
   the compiled module through the kernel; `prog` and `spec` do not use
   `Classical.choice` and the semantics' well-formedness checker
   (`LHL.checkProgram`, `LHL.Conc.checkCProgram`) reduces to `true` on `prog`;
   the frozen region registered only definitions in the
   environment (no instance, simp lemma, macro, parser, attribute), read from
   Lean's own records rather than the text; the verdict theorem's type is
   exactly the semantics' statement (`LHL.Holds`, `LHL.Conc.CHolds`) on
   `<ns>.spec <ns>.prog`, or its `Not`, with `spec : LHL.Spec` / `LHL.Conc.CSpec`
   and `prog : LHL.Program` / `LHL.Conc.CProgram`; the file
   imports only the semantics' allowed modules;
   the theorem depends on no axiom beyond `propext`, `Classical.choice`,
   `Quot.sound` (no `sorryAx`, no `native_decide`).

The semantics is the file name's: `Verify.lean` and `Verify_wp.lean` select the
sequential semantics (key `wp`: the while language, `LHL`), `Verify_sc.lean` the
concurrent one (key `sc`: SC interleavings, `LHLConc`).

The Lean root is `--root`, else `../lean` from this script (the trusted
package `breeze/lean`), never a directory the attempt could have written. Run:

    breeze_check.py [--root DIR] .code-proof/breeze/<name>/Verify.lean
    breeze_check.py --freeze .code-proof/breeze/<name>/Verify.lean     # the hash only

Prints `breeze-check: PASS <theorem> (proof|refutation)` or
`breeze-check: FAIL <gate>: <reason>` as its FIRST line, then Lean's output if
the run failed, with every line that starts `breeze-check:` defanged.
Exit codes: 0 pass, 1 fail, 2 usage error.
"""

import argparse
import contextlib
import hashlib
import os
import re
import signal
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

TIMEOUT_S = 900
AUDIT_TIMEOUT_S = 300
AUDIT = Path(__file__).resolve().with_name("BreezeAudit.lean")
#: Read once, here: the agent's file runs code while it compiles, and could
#: rewrite `BreezeAudit.lean` on disk before the audit starts. The audit runs from
#: a copy of these bytes, in a directory made after that code has finished.
AUDIT_SRC = AUDIT.read_bytes()

NAMESPACE = re.compile(r"^namespace\s+(\S+)", re.M)
ANY_VERDICT = re.compile(r"^theorem\s+(\w+_(?:not_)?ok)\b", re.M)
SECTION = re.compile(r"^/-! ## (\w+)", re.M)
FROZEN = re.compile(r"^frozen:\s*`?([0-9a-f]{64})`?", re.M)
#: The exact modules a run may import, per semantics (BreezeAudit.lean's `semanticsOf`
#: is the trusted copy): every module of the pinned `LHL` (wp) and `LHLConc` (sc)
#: snapshots, and LhlSkill's. Some reach `Lean` (`LHL.WP.WP` and `LHL.WP.WPHelpers` for
#: the WP tactics and simp sets, `LHL.WfCheck` through `Std`, `LHLConc.RG.Tactic`):
#: allowed for these pinned, vendored modules only
#: (`docs/specs/2026-11-26-breeze-semantics.md`); the text rules below still keep the
#: file itself from running code of its own. A root prefix is not enough: a module
#: outside the snapshots could re-export `Lean`.
WP_IMPORTS = frozenset(
    {
        "LHL.Core",
        "LHL.Wf",
        "LHL.WfCheck",
        "LHL.Notation",
        "LHL.Interp.Sound",
        "LHL.Interp.Complete",
        "LHL.Interp.Fast",
        "LHL.Interp.Program",
        "LHL.Lib.Data",
        "LHL.Lib.Eval",
        "LHL.Logic.Tables",
        "LHL.Logic.Contracts",
        "LHL.WP.WP",
        "LHL.WP.WPHelpers",
        "LHL.WP.WPSoundAndComplete",
        "LhlSkill",
        "LhlSkill.Entry",
    }
)
SC_IMPORTS = frozenset(
    {
        "LHLConc.Syntax",
        "LHLConc.Semantics",
        "LHLConc.Notation",
        "LHLConc.Wf",
        "LHLConc.WfCheck",
        "LHLConc.Lemmas",
        "LHLConc.RG",
        "LHLConc.RG.Assn",
        "LHLConc.RG.Triple",
        "LHLConc.RG.Rules",
        "LHLConc.RG.Par",
        "LHLConc.RG.Call",
        "LHLConc.RG.Arrays",
        "LHLConc.RG.Tactic",
        "LHLConc.RG.Program",
        "LhlSkill.Conc",
    }
)
ALLOWED_IMPORTS: dict[str, frozenset[str]] = {
    "wp": WP_IMPORTS,
    "sc": WP_IMPORTS | SC_IMPORTS,
}
#: The Lean library each semantics needs built before its file compiles.
LIBRARY = {"wp": ("BreezeWp", "LhlSkill"), "sc": ("BreezeSc", "LhlSkill")}
#: Attributes a file may use after the freeze: `simp` and `irreducible`. Nothing else,
#: anywhere (the frozen region registers none at all; the audit reads Lean's records for
#: that).
ALLOWED_ATTRS = frozenset({"simp", "irreducible"})
ATTR_USE = re.compile(r"@\[([^\]]*)\]|(?<![\w.])attribute\s*\[([^\]]*)\]")
VERIFY_NAME = re.compile(r"Verify(?:_(wp|sc))?\.lean")


def semantics_of(path: Path) -> str | None:
    """The semantics a file is checked under, from its name; None if not a Verify file."""
    m = VERIFY_NAME.fullmatch(path.name)
    return None if m is None else (m.group(1) or "wp")


def ledger_of(path: Path) -> Path:
    """`LEDGER.md` beside `Verify.lean`, `LEDGER_<sem>.md` beside `Verify_<sem>.lean`."""
    m = VERIFY_NAME.fullmatch(path.name)
    sem = m.group(1) if m else None
    return path.parent / ("LEDGER.md" if sem is None else f"LEDGER_{sem}.md")


#: Commands that extend the syntax, run code at elaboration, or hide a gap: none
#: may appear in the frozen region, where they could change what the spec text
#: means. The proof region needs no such list: the audit reads terms, not text.
FORBIDDEN = re.compile(
    r"(?<![\w.])(?:macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|"
    r"elab|elab_rules|declare_syntax_cat|run_cmd|run_elab|run_meta|initialize|"
    r"builtin_initialize|unif_hint|app_unexpander|attribute|local|scoped|unsafe|"
    r"partial|extern|implemented_by|native_decide|sorry|sorryAx|admit|axiom|opaque|"
    r"instance|deriving|import)(?![\w.])|#eval|#print|#guard_msgs|#reduce|set_option"
)


#: What gives a file code of its own at compile time, or a way to write outside
#: its output. None of it is in a proof: the examples use none. Checked on the
#: whole file, strings and comments blanked. The compile is still treated as
#: hostile (see `lean`); this is the second layer, not the first.
NO_COMPILE_TIME_CODE = re.compile(
    r"(?<![\w.])(?:macro|macro_rules|syntax|elab|elab_rules|declare_syntax_cat|"
    r"run_cmd|run_elab|run_meta|run_tac|by_elab|initialize|builtin_initialize|unsafe|extern|"
    r"implemented_by|unif_hint|app_unexpander|IO|System|Lean)(?![\w'])"
    r"(?:\.\w)?|#eval|#exit|#guard_msgs|@\[(?:macro|term_elab|command_elab|tactic)"
)


@dataclass
class Result:
    ok: bool
    line: str
    details: str = ""


def run(argv: list[str], cwd: Path, timeout: int) -> tuple[int, str]:
    """`argv` in its own session; a timeout kills the whole tree (`lake` leaves
    its `lean` running otherwise). Stdlib only: the checker ships alone."""
    proc = subprocess.Popen(
        argv,
        cwd=cwd,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        errors="replace",
        start_new_session=True,
    )
    try:
        out, _ = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        proc.communicate()
        return -1, f"timed out after {timeout} s"
    # Whatever the agent's code left running in the group dies with the run.
    with contextlib.suppress(ProcessLookupError, PermissionError):
        os.killpg(proc.pid, signal.SIGKILL)
    return proc.returncode, out


def checkout_root(explicit: Path | None) -> Path:
    """The Lean package: `--root`, else `breeze/lean`, the trusted package next
    to this script. Never discovered from the file under check: the attempt
    writes there, and a planted lakefile would choose the Lean libraries."""
    if explicit is not None:
        return explicit.resolve()
    root = Path(__file__).resolve().parent.parent / "lean"
    if not (root / "lakefile.toml").is_file():
        raise SystemExit(f"breeze-check: no Lean package at {root}; use --root")
    return root


def strip(src: str) -> str:
    """`src` with comments and string/char literals blanked (newlines kept), so
    the rules below read code only. Lean's lexical forms: `--` and nested
    `/- -/` comments, `"..."` with escapes, `r#"..."#`, `'c'` and `'\\n'`,
    and `«...»` identifiers (kept as `_`, still an identifier)."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c = src[i]
        two = src[i : i + 2]
        if depth:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif two == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif two == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif c == "r" and re.match(r'r#*"', src[i:]) and not _ident_before(out):
            m = re.match(r'r(#*)"', src[i:])
            assert m is not None
            end = src.find('"' + m.group(1), i + m.end())
            end = n if end < 0 else end + 1 + len(m.group(1))
            out.append("".join("\n" if ch == "\n" else " " for ch in src[i:end]))
            i = end
        elif c == "«":
            # `«a"»` is one identifier; left alone it opens an unterminated
            # string below and blanks the code that follows it.
            end = src.find("»", i)
            end = n if end < 0 else end + 1
            out.append("".join("\n" if ch == "\n" else "_" for ch in src[i:end]))
            i = end
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            end = min(j + 1, n)
            out.append("".join("\n" if ch == "\n" else " " for ch in src[i:end]))
            i = end
        elif c == "'" and not _ident_before(out):
            m = re.match(r"'(?:\\(?:x..|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'", src[i:])
            if m:
                out.append(" " * m.end())
                i += m.end()
            else:
                out.append(c)
                i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def _ident_before(out: list[str]) -> bool:
    return bool(out) and (out[-1].isalnum() or out[-1] in "_'.!?")


def frozen_region(src: str) -> str:
    """What the freeze covers: the top of the file through the end of the
    `Specification` section, imports, encoding and spec included."""
    spec = re.search(r"^/-! ## Specification", src, re.M)
    if spec is None:
        return src
    nxt = re.search(r"^/-! ## ", src[spec.end() :], re.M)
    return src if nxt is None else src[: spec.end() + nxt.start()]


def frozen_hash(src: str) -> str:
    """What `breeze-freeze` prints."""
    return hashlib.sha256(frozen_region(src).encode()).hexdigest()


def form(src: str, sem: str = "wp") -> tuple[str, str, bool] | Result:
    """(namespace, theorem, is_refutation), or the failure."""
    code = strip(src)
    head = code[: code.index("namespace")] if "namespace" in code else code
    for line in head.splitlines():
        t = line.strip()
        if not t:
            continue
        m = re.fullmatch(r"import\s+(\S+)", t)
        if m is None:
            return Result(False, f"FAIL form: only `import` lines before `namespace`: {t!r}")
        if m.group(1) not in ALLOWED_IMPORTS[sem]:
            return Result(
                False,
                f"FAIL form: import {m.group(1)} is not an allowed {sem} module "
                f"({', '.join(sorted(ALLOWED_IMPORTS[sem]))})",
            )
    namespaces = re.findall(r"^namespace\s+(\S+)\s*$", code, re.M)
    if len(namespaces) != 1:
        return Result(False, f"FAIL form: expected exactly one `namespace`, found {namespaces}")
    names = SECTION.findall(src)
    if "Encoding" not in names or "Specification" not in names:
        return Result(
            False,
            "FAIL form: need `/-! ## Encoding` and `/-! ## Specification` sections",
        )
    if names.index("Encoding") > names.index("Specification"):
        return Result(False, "FAIL form: `Encoding` must come before `Specification`")
    if m := NO_COMPILE_TIME_CODE.search(code):
        return Result(False, f"FAIL form: `{m.group(0)}` is not allowed in the file")
    for m in ATTR_USE.finditer(code):
        for item in (m.group(1) if m.group(1) is not None else m.group(2)).split(","):
            words = item.split()
            while words and words[0] in ("local", "scoped", "-"):
                words = words[1:]
            name = words[0].lstrip("-") if words else ""
            if name not in ALLOWED_ATTRS:
                return Result(
                    False,
                    f"FAIL form: attribute `{item.strip()}` is not allowed "
                    f"(only {', '.join(sorted(ALLOWED_ATTRS))}, after the freeze)",
                )
    frozen_code = strip(frozen_region(src))
    if m := FORBIDDEN.search(frozen_code[frozen_code.index("namespace") :]):
        return Result(False, f"FAIL form: `{m.group(0)}` is not allowed in the frozen region")
    rest = code[len(frozen_code) :]
    verdicts = ANY_VERDICT.findall(rest)
    if len(verdicts) != 1 or ANY_VERDICT.findall(frozen_code):
        return Result(
            False,
            "FAIL form: expected one `theorem <x>_ok` or `<x>_not_ok` after the "
            f"specification and none before; found {verdicts}",
        )
    return namespaces[0], verdicts[0], verdicts[0].endswith("_not_ok")


def compile_module(root: Path, tmp: Path, stem: str, text: str) -> Result:
    """Compile `text` as module `stem` in `tmp`; the `.olean` stays there. The
    compile runs unconfined; the harness's sandbox is the confinement."""
    (tmp / f"{stem}.lean").write_text(text)
    argv = [
        "lake",
        "env",
        "lean",
        "-R",
        str(tmp),
        "-o",
        str(tmp / f"{stem}.olean"),
        str(tmp / f"{stem}.lean"),
    ]
    rc, out = run(argv, root, TIMEOUT_S)
    out = out.replace(str(tmp) + "/", "")
    errors = [ln for ln in out.splitlines() if ": error" in ln]
    if rc != 0 or errors or not (tmp / f"{stem}.olean").is_file():
        why = out.strip() if rc == -1 else f"{len(errors)} error(s)"
        return Result(False, f"FAIL compile: {why}", out)
    return Result(True, "")


def audit(
    root: Path,
    olean: Path,
    frozen_olean: Path,
    audit_lean: Path,
    ns: str,
    name: str,
    neg: bool,
    sem: str = "wp",
) -> Result:
    rc, out = run(
        [
            "lake",
            "env",
            "lean",
            "--run",
            str(audit_lean),
            str(olean),
            str(frozen_olean),
            ns,
            name,
            "1" if neg else "0",
            sem,
        ],
        root,
        AUDIT_TIMEOUT_S,
    )
    lines = [ln for ln in out.splitlines() if ln.startswith("breeze-audit:")]
    if rc == 0 and len(lines) == 1 and lines[0].startswith("breeze-audit: OK"):
        return Result(True, "")
    why = lines[0].removeprefix("breeze-audit: FAIL ") if lines else out[-300:].strip()
    return Result(False, f"FAIL audit: {why}", out)


def lean(
    root: Path, path: Path, ns: str, name: str, neg: bool, src: str, sem: str = "wp"
) -> Result:
    """Compile the agent's file, then, once its code has stopped, everything
    the verdict rests on in directories it never saw.

    The file runs code while it compiles (`#eval`, `elab`, an initializer, a
    plugin) with this process's permissions, so nothing it could have touched
    is trusted: not the directory it compiled in, not anything already on disk.
    It gets a directory of its own; the checked `.olean` is read once it has
    exited and its process group is dead (`run` kills the group); the frozen
    region is compiled afterwards from the checker's own copy of the text, in a
    second fresh directory; and the audit runs from the bytes of `BreezeAudit.lean`
    read at start-up, written into a third. An agent that overwrites the files
    in its own directory changes only its own `.olean`, which is what is being
    audited anyway.
    """
    with tempfile.TemporaryDirectory(prefix="breeze-check-run-") as d:
        r = compile_module(root, Path(d), "CheckedRun", src)
        if not r.ok:
            return Result(
                False,
                r.line.replace("FAIL compile:", f"FAIL compile ({path.name}):", 1),
                r.details,
            )
        # Frozen-region and audit directories exist only from here on.
        with tempfile.TemporaryDirectory(prefix="breeze-check-frozen-") as f:
            fr = compile_module(root, Path(f), "FrozenRun", frozen_region(src))
            if not fr.ok:
                return Result(
                    False,
                    fr.line.replace("FAIL compile:", "FAIL compile (the frozen region alone):", 1),
                    fr.details,
                )
            with tempfile.TemporaryDirectory(prefix="breeze-check-audit-") as a:
                audit_lean = Path(a) / "BreezeAudit.lean"
                audit_lean.write_bytes(AUDIT_SRC)
                return audit(
                    root,
                    Path(d) / "CheckedRun.olean",
                    Path(f) / "FrozenRun.olean",
                    audit_lean,
                    ns,
                    name,
                    neg,
                    sem,
                )


def frozen(path: Path, src: str) -> Result:
    ledger = ledger_of(path)
    if not ledger.is_file():
        return Result(False, f"FAIL frozen: no {ledger.name} beside the file")
    recorded = FROZEN.findall(ledger.read_text(errors="replace"))
    if not recorded:
        return Result(False, f"FAIL frozen: {ledger.name} has no `frozen: <sha256>` line")
    now = frozen_hash(src)
    if recorded[-1] != now:
        return Result(
            False,
            f"FAIL frozen: hash {now[:12]} of the imports, encoding and spec differs "
            f"from the last recorded {recorded[-1][:12]}",
        )
    return Result(True, "")


def build_library(root: Path, sem: str) -> Result:
    """The semantics' library of the trusted package, built before the file compiles
    (fast when it is current). Runs before the agent's code does."""
    libs = LIBRARY[sem]
    rc, out = run(["lake", "build", *libs], root, TIMEOUT_S)
    if rc != 0:
        return Result(False, f"FAIL compile: lake build {' '.join(libs)} failed", out)
    return Result(True, "")


def check(path: Path, root: Path | None = None) -> Result:
    sem = semantics_of(path)
    if sem is None:
        return Result(False, "FAIL form: the file must be Verify.lean or Verify_<wp|sc>.lean")
    src = path.read_text(errors="replace")
    f = form(src, sem)
    if isinstance(f, Result):
        return f
    ns, name, neg = f
    if not (r := frozen(path, src)).ok:
        return r
    # Diagnose form and freeze failures without requiring a Lean checkout.
    root = checkout_root(root)
    if not (r := build_library(root, sem)).ok:
        return r
    if not (r := lean(root, path, ns, name, neg, src, sem)).ok:
        return r
    return Result(True, f"PASS {name} ({sem} {'refutation' if neg else 'proof'})")


def defang(text: str) -> str:
    """Lean's output holds whatever the agent's file printed: no line of it may
    look like one of ours."""
    return "\n".join(
        "| " + ln if ln.lstrip().startswith(("breeze-check:", "breeze-audit:")) else ln
        for ln in text.splitlines()
    )


def main() -> int:
    ap = argparse.ArgumentParser(
        description=__doc__.splitlines()[0],
        epilog=(
            "Supported launcher: execute breeze_check.py with uv and an already-installed "
            "Python 3.13 (==3.13.*); offline, no Python downloads. "
            "Run scripts/preflight.sh before checking a proof."
        ),
    )
    ap.add_argument("file", type=Path)
    ap.add_argument(
        "--root", type=Path, help="the Lean package (default: ../lean from this script)"
    )
    ap.add_argument("--freeze", action="store_true", help="print the freeze hash only")
    args = ap.parse_args()
    if not args.file.is_file():
        print(f"breeze-check: no such file {args.file}", file=sys.stderr)
        return 2
    if args.freeze:
        print(frozen_hash(args.file.read_text(errors="replace")))
        return 0
    r = check(args.file, args.root)
    print(f"breeze-check: {r.line}")
    if r.details and not r.ok:
        print(defang(r.details).rstrip())
    return 0 if r.ok else 1


if __name__ == "__main__":
    sys.exit(main())
