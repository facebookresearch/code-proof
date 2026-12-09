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

"""Find forbidden constructs in a Lake project's Lean sources, outside comments.

Usage: lean_scan.py PATTERN ROOT [--exclude PATH]...
  PATTERN  a Python regex (grep -E syntax works: \\b, |, groups)
  ROOT     the project; every *.lean below it except .lake/ directories is scanned
  PATH     a file to skip, relative to ROOT as `./a/B.lean` (the owner's challenge)
Prints one `file:line: match  | text` per hit; exit 0 if none, 1 if any.

Line comments (`--`) and block and doc comments (`/- -/`, `/-- -/`, `/-! -/`, nested) are
blanked before matching, so a doc comment that names `axiom` or `native_decide` is not a hit.
String, char and «name» literals are kept: a forbidden word inside one still counts. A
misread literal can only keep text, never blank code. `#print axioms` stays the real check.
"""

from __future__ import annotations  # run by python3 3.9 too: annotations stay strings

import os
import re
import sys


def strip_comments(src: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c, two = src[i], src[i : i + 2]
        if depth:  # inside a block comment: keep newlines only
            if two == "/-":
                depth, i = depth + 1, i + 2
                out.append("  ")
            elif two == "-/":
                depth, i = depth - 1, i + 2
                out.append("  ")
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        if two == "/-":
            depth, i = 1, i + 2
            out.append("  ")
        elif two == "--":
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"' or (
            c == "r" and re.match(r'r#*"', src[i:]) and not (i and is_ident(src[i - 1]))
        ):
            j = literal_end(src, i)
            out.append(src[i:j])
            i = j
        elif c == "'" and not (i and is_ident(src[i - 1])):
            m = re.match(r"'(\\(x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'", src[i:])
            j = i + (m.end() if m else 1)
            out.append(src[i:j])
            i = j
        elif c == "«":
            j = src.find("»", i)
            j = n if j < 0 else j + 1
            out.append(src[i:j])
            i = j
        else:
            out.append(c)
            i += 1
    return "".join(out)


def is_ident(c: str) -> bool:
    return c.isalnum() or c in "_'!?."


def literal_end(src: str, i: int) -> int:
    """End of the string literal starting at i ("...", r"...", r#"..."#)."""
    m = re.match(r'r(#*)"', src[i:])
    if m:
        close = '"' + m.group(1)
        j = src.find(close, i + m.end())
        return len(src) if j < 0 else j + len(close)
    j = i + 1
    while j < len(src):
        if src[j] == "\\":
            j += 2
        elif src[j] == '"':
            return j + 1
        else:
            j += 1
    return len(src)


def main() -> None:
    args, excl = [], set()
    it = iter(sys.argv[1:])
    for a in it:
        if a == "--exclude":
            excl.add(os.path.normpath(next(it, "")))
        else:
            args.append(a)
    if len(args) != 2:
        print(__doc__.strip().splitlines()[2], file=sys.stderr)
        sys.exit(2)
    pat, root = re.compile(args[0]), args[1]
    hits = 0
    for d, dirs, files in os.walk(root):
        dirs[:] = sorted(
            x
            for x in dirs
            if x != ".lake"
            and os.path.normpath(os.path.relpath(os.path.join(d, x), root)) not in excl
        )
        for f in sorted(files):
            if not f.endswith(".lean"):
                continue
            p = os.path.join(d, f)
            rel = os.path.normpath(os.path.relpath(p, root))
            if rel in excl:
                continue
            with open(p, encoding="utf-8", errors="replace") as fh:
                text = fh.read()
            raw = text.splitlines()
            for k, line in enumerate(strip_comments(text).splitlines()):
                m = pat.search(line)
                if m:
                    hits += 1
                    print(f"./{rel}:{k + 1}: {m.group(0)}  | {raw[k].strip()}")
    sys.exit(1 if hits else 0)


if __name__ == "__main__":
    main()
