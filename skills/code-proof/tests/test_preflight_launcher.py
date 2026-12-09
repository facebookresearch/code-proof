#!/usr/bin/env python3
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

"""Offline launcher/preflight regressions: stub uv and Lean, never network or proofs.

Run: python3 skills/code-proof/tests/test_preflight_launcher.py
The successful uv stub executes help/freeze with this test's Python; it is not
an observation of a real uv-managed Python 3.13. Its argument/header checks
model the supported launcher contract, including rejection of other versions.
"""

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SKILL = Path(__file__).resolve().parent.parent
BASH = shutil.which("bash")
assert BASH is not None


class LauncherPreflight(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory(prefix="code-proof-launcher-test-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.skill = self.root / "skill with spaces"
        self.bin = self.root / "bin"
        self.bin.mkdir()
        self.calls = self.root / "calls"
        self.calls.write_text("")
        for relative in (
            "config.env",
            "scripts/memory-budget.sh",
            "scripts/preflight.sh",
            "breeze/bin/breeze_check.py",
            "breeze/bin/breeze-freeze",
            "breeze/bin/BreezeAudit.lean",
            "breeze/lean/lean-toolchain",
        ):
            source = SKILL / relative
            dest = self.skill / relative
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, dest)
        self.semantics = self.root / "semantics"
        self.semantics.mkdir()
        self.toolchain = (self.skill / "breeze/lean/lean-toolchain").read_text()
        (self.semantics / "lean-toolchain").write_text(self.toolchain)
        # An allowlist PATH prevents the host's uv, Python, Lean or network clients leaking in.
        for tool in (
            "bash",
            "env",
            "dirname",
            "awk",
            "cat",
            "tail",
            "sed",
            "head",
            "cut",
            "grep",
            "find",
            "wc",
            "tr",
            "df",
        ):
            executable = shutil.which(tool)
            assert executable is not None, tool
            (self.bin / tool).symlink_to(executable)
        # Mirror config.env: nproc is optional; macOS uses sysctl for CPUs and RAM.
        for tool in ("nproc", "sysctl"):
            if executable := shutil.which(tool):
                (self.bin / tool).symlink_to(executable)
        self.env = {
            "PATH": str(self.bin),
            "HOME": str(self.root / "home"),
            "LHL_DIST": "elan",
            "LEANSEM_DIR": str(self.semantics),
            "CALLS": str(self.calls),
            "UV_MODE": "ready",
            "LAKE_FAIL": "0",
        }
        self.stub("elan", 'printf "elan %s\\n" "$*" >>"$CALLS"\nexit 0\n')
        self.stub(
            "lean",
            'printf "lean %s\\n" "$*" >>"$CALLS"\nprintf \'%s\\n\' \'Lean (version 4.35.0)\'\n',
        )
        self.stub(
            "lake",
            'printf "lake %s\\n" "$*" >>"$CALLS"\nexit "$LAKE_FAIL"\n',
        )
        # Log local revision inspection; no Git or timeout stub starts a child or uses the network.
        self.stub("git", 'printf "git %s\\n" "$*" >>"$CALLS"\nexit 1\n')
        self.stub("timeout", 'printf "timeout %s\\n" "$*" >>"$CALLS"\nexit 1\n')
        for tool in (
            "curl",
            "wget",
            "pip",
            "pip3",
            "python3",
            "gcc",
            "rustc",
            "cargo",
            "go",
            "gh",
            "systemd-run",
        ):
            self.stub(tool, f'printf "FORBIDDEN {tool} %s\\n" "$*" >>"$CALLS"\nexit 99\n')
        self.checker = self.skill / "breeze/bin/breeze_check.py"
        self.preflight = self.skill / "scripts/preflight.sh"

    def stub(self, name: str, body: str) -> None:
        path = self.bin / name
        path.write_text(f"#!{BASH}\n{body}")
        path.chmod(0o755)

    def uv(self) -> None:
        path = self.bin / "uv"
        path.write_text(
            f"#!{sys.executable}\n"
            "import os, pathlib, subprocess, sys\n"
            "args = sys.argv[1:]\n"
            "with open(os.environ['CALLS'], 'a') as f:\n"
            "    f.write('uv ' + repr(args) + '\\n')\n"
            "assert args[:4] == ['run', '--offline', '--no-python-downloads', '--script'], args\n"
            "assert '# requires-python = \"==3.13.*\"' in pathlib.Path(args[4]).read_text()\n"
            "mode = os.environ['UV_MODE']\n"
            "if mode == 'broken':\n"
            "    print('uv unusable', file=sys.stderr)\n"
            "    sys.exit(126)\n"
            "if mode != 'ready':\n"
            "    message = 'No usable Python ==3.13.*; found ' + mode + '; downloads disabled'\n"
            "    print(message, file=sys.stderr)\n"
            "    sys.exit(2)\n"
            "sys.exit(subprocess.call([sys.executable, *args[4:]]))\n"
        )
        path.chmod(0o755)

    def run_command(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            args,
            cwd=self.root,
            env=self.env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=15,
            check=False,
        )

    def run_preflight(self, *args: str) -> subprocess.CompletedProcess[str]:
        return self.run_command(BASH, str(self.preflight), *args)

    def breeze_entries(self) -> tuple[tuple[str, ...], ...]:
        return ((), ("--lane", "breeze", "--semantics", "wp,sc"))

    def non_breeze_entries(self) -> tuple[tuple[str, str], ...]:
        # Inert fixtures; mock Cert's supported platform independently of the test host.
        self.stub("uname", 'case "$1" in -s) echo Linux ;; -m) echo x86_64 ;; *) exit 1 ;; esac\n')
        (self.semantics / "lakefile.toml").write_text('name = "Fixture"\n')
        source = self.root / "fixture.c"
        source.write_text("int fixture(void) { return 0; }\n")
        pc = self.root / "proofcert"
        verifier = pc / "verifier"
        verifier.mkdir(parents=True)
        (verifier / "lakefile.toml").write_text('name = "Fixture"\n')
        (verifier / "lean-toolchain").write_text(self.toolchain)
        self.env["PROOFCERT_DIR"] = str(pc)
        return (("flight", str(source)), ("cert", str(source)))

    def assert_stopped_before_children(self, result: subprocess.CompletedProcess[str]) -> None:
        self.assertEqual(result.returncode, 3, result.stdout)
        self.assertIn("STOP  breeze checker launcher:", result.stdout)
        self.assertIn("PREFLIGHT: 1 STOP(s). Report them to the human and wait.", result.stdout)
        self.assertNotIn("COMMON OK", result.stdout)
        self.assertNotIn("PREFLIGHT OK", result.stdout)
        self.assertNotIn("OK    elan:", result.stdout)
        self.assertNotIn("OK    toolchain:", result.stdout)
        calls = self.calls.read_text().splitlines()
        # Only the failing uv help probe is allowed, never any later Lean/compiler/network child.
        self.assertEqual(len(calls), int((self.bin / "uv").exists()), calls)
        for call in calls:
            self.assertTrue(call.startswith("uv "), calls)
            self.assertIn("--help", call)

    def test_no_uv_common_and_breeze_stop_before_children(self) -> None:
        for args in self.breeze_entries():
            with self.subTest(args=args):
                self.calls.write_text("")
                result = self.run_preflight(*args)
                self.assert_stopped_before_children(result)
                self.assertIn("uv missing (not on PATH)", result.stdout)
                self.assertIn("Python 3.13 (==3.13.*)", result.stdout)
                self.assertIn("--help", result.stdout)
        help_result = self.run_command(str(self.checker), "--help")
        self.assertNotEqual(help_result.returncode, 0)
        self.assertIn("uv", help_result.stdout)

    def test_broken_uv_common_and_breeze_stop_before_children(self) -> None:
        self.uv()
        self.env["UV_MODE"] = "broken"
        for args in self.breeze_entries():
            with self.subTest(args=args):
                self.calls.write_text("")
                result = self.run_preflight(*args)
                self.assert_stopped_before_children(result)
                self.assertIn("uv unusable", result.stdout)

    def test_missing_or_wrong_python_common_and_breeze_stop_without_downloads(self) -> None:
        self.uv()
        entries = self.breeze_entries()
        for version in ("missing", "3.12", "3.14"):
            self.env["UV_MODE"] = version
            for args in entries:
                with self.subTest(version=version, args=args):
                    self.calls.write_text("")
                    result = self.run_preflight(*args)
                    self.assert_stopped_before_children(result)
                    self.assertIn("No usable Python ==3.13.*", result.stdout)
                    self.assertIn("downloads disabled", result.stdout)
            help_result = self.run_command(str(self.checker), "--help")
            self.assertNotEqual(help_result.returncode, 0)
            self.assertIn("No usable Python ==3.13.*", help_result.stdout)

    def test_usable_launcher_common_and_breeze_builds_after_help(self) -> None:
        self.uv()
        for args, builds in (
            ((), ["lake build"]),
            (
                ("--lane", "breeze", "--semantics", "wp,sc"),
                ["lake build", "lake build BreezeSc"],
            ),
        ):
            with self.subTest(args=args):
                self.calls.write_text("")
                result = self.run_preflight(*args)
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertIn("OK    breeze checker launcher:", result.stdout)
                calls = self.calls.read_text().splitlines()
                self.assertTrue(calls[0].startswith("uv "), calls)
                self.assertIn("--help", calls[0])
                self.assertEqual(calls[1:], builds)

    def test_flight_and_cert_skip_launcher_with_missing_uv_or_python(self) -> None:
        entries = self.non_breeze_entries()
        # The explicit --lane wins over a conflicting environment default.
        self.env["CODE_PROOF_LANE"] = "breeze"
        for uv_installed in (False, True):
            if uv_installed:
                self.uv()
                self.env["UV_MODE"] = "missing"
            for lane, source in entries:
                with self.subTest(lane=lane, uv_installed=uv_installed):
                    self.calls.write_text("")
                    result = self.run_preflight("--lane", lane, source)
                    calls = self.calls.read_text().splitlines()
                    self.assertEqual(result.returncode, 0, result.stdout)
                    self.assertNotIn("breeze checker launcher:", result.stdout)
                    self.assertFalse(
                        any(call.startswith(("uv ", "FORBIDDEN ")) for call in calls), calls
                    )
                    self.assertIn("lake build", calls)
                    if lane == "flight":
                        self.assertIn("lean --version", calls)
                        self.assertIn("WARN  C: missing", result.stdout)
                        self.assertIn("WARN  network:", result.stdout)
                        self.assertFalse(
                            any(call.startswith("git ls-remote ") for call in calls), calls
                        )
                    else:
                        self.assertIn("OK    toolchain: proofcert matches", result.stdout)
                        self.assertIn("OK    target: 1 C source/header file(s)", result.stdout)

    def test_flight_and_cert_preserve_lean_stops_without_uv(self) -> None:
        (self.bin / "lean").unlink()
        (self.semantics / "lean-toolchain").write_text("leanprover/lean4:v0.0.0\n")
        for lane, source in self.non_breeze_entries():
            with self.subTest(lane=lane):
                self.calls.write_text("")
                result = self.run_preflight("--lane", lane, source)
                self.assertEqual(result.returncode, 3, result.stdout)
                self.assertNotIn("breeze checker launcher:", result.stdout)
                self.assertIn("STOP  lean missing", result.stdout)
                self.assertIn("STOP  toolchain mismatch:", result.stdout)
                self.assertNotIn("lake ", self.calls.read_text())

    def test_sysctl_cpu_fallback_without_nproc(self) -> None:
        (self.bin / "nproc").unlink(missing_ok=True)
        (self.bin / "sysctl").unlink(missing_ok=True)
        self.stub(
            "sysctl",
            "[[ $1 == -n ]] || exit 1\n"
            'case "$2" in hw.ncpu) echo 7 ;; hw.memsize) echo 8589934592 ;; *) exit 1 ;; esac\n',
        )
        result = self.run_command(
            BASH,
            "-uc",
            'source "$1"; printf "%s\\n" "$MACHINE_CPUS"',
            "bash",
            str(self.skill / "config.env"),
        )
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual(result.stdout, "7\n")

    def test_env_selected_breeze_requires_launcher(self) -> None:
        self.env["CODE_PROOF_LANE"] = "breeze"
        self.assert_stopped_before_children(self.run_preflight())

    def test_pre_rename_lane_variable_still_selects(self) -> None:
        # ANTONY_LANE, the name before the rename, still picks the lane: flight skips the
        # launcher probe that the no-lane path (uv missing here) would STOP on.
        source = dict(self.non_breeze_entries())["flight"]
        self.env["ANTONY_LANE"] = "flight"
        result = self.run_preflight(source)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("breeze checker launcher:", result.stdout)
        self.assertIn("WARN  C: missing", result.stdout)

    def test_help_describes_same_policy_and_runs_no_lean(self) -> None:
        self.uv()
        result = self.run_command(str(self.checker), "--help")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("Supported launcher:", result.stdout)
        self.assertIn("uv", result.stdout)
        self.assertIn("Python 3.13 (==3.13.*)", result.stdout)
        self.assertIn("offline, no Python downloads", result.stdout)
        self.assertIn("scripts/preflight.sh", result.stdout)
        self.assertNotIn("lake ", self.calls.read_text())

    def test_freeze_uses_same_launcher_and_hash(self) -> None:
        self.uv()
        candidate = self.root / "Verify.lean"
        candidate.write_text(
            "namespace Sample\n/-! ## Encoding -/\ndef prog := 1\n"
            "/-! ## Specification -/\ndef spec := True\n/-! ## Proof -/\nend Sample\n"
        )
        direct = self.run_command(str(self.checker), "--freeze", str(candidate))
        wrapped = self.run_command(str(self.skill / "breeze/bin/breeze-freeze"), str(candidate))
        self.assertEqual(direct.returncode, 0, direct.stdout)
        self.assertEqual(wrapped.returncode, 0, wrapped.stdout)
        self.assertEqual(direct.stdout, wrapped.stdout)
        self.assertRegex(direct.stdout, r"^[0-9a-f]{64}\n$")
        self.assertEqual(self.calls.read_text().count("uv "), 2)
        self.assertNotIn("lake ", self.calls.read_text())
        self.assertNotIn("FORBIDDEN", self.calls.read_text())

    def test_missing_lean_is_still_a_stop(self) -> None:
        self.uv()
        (self.bin / "lean").unlink()
        result = self.run_preflight()
        self.assertEqual(result.returncode, 3, result.stdout)
        self.assertIn("STOP  lean missing", result.stdout)
        self.assertNotIn("lake ", self.calls.read_text())

    def test_toolchain_mismatch_is_still_a_stop(self) -> None:
        self.uv()
        (self.semantics / "lean-toolchain").write_text("leanprover/lean4:v0.0.0\n")
        result = self.run_preflight()
        self.assertEqual(result.returncode, 3, result.stdout)
        self.assertIn("STOP  toolchain mismatch", result.stdout)
        self.assertNotIn("lake ", self.calls.read_text())

    def test_lean_build_failure_is_still_a_stop(self) -> None:
        self.uv()
        self.env["LAKE_FAIL"] = "1"
        result = self.run_preflight()
        self.assertEqual(result.returncode, 3, result.stdout)
        self.assertIn("STOP  lake build failed", result.stdout)

    def test_bad_usage_never_runs_launcher_or_lean(self) -> None:
        self.uv()
        result = self.run_preflight("--lane", "invalid")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertEqual(self.calls.read_text(), "")

    def test_rc11_semantics_is_bad_usage(self) -> None:
        self.uv()
        for semantics in ("rc11", "wp,sc,rc11"):
            with self.subTest(semantics=semantics):
                self.calls.write_text("")
                result = self.run_preflight("--lane", "breeze", "--semantics", semantics)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn("rc11 is no longer supported", result.stdout)
                self.assertEqual(self.calls.read_text(), "")


if __name__ == "__main__":
    unittest.main()
