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

"""Self-test for scripts/lean_scan.py: python3 skills/code-proof/tests/test_lean_scan.py"""

import subprocess
import sys
import tempfile
from pathlib import Path

SCAN = Path(__file__).resolve().parent.parent / "scripts" / "lean_scan.py"
PAT = r"\b(sorry|axiom|native_decide|macro_rules)\b"
CASES = [  # (source, expected hit lines)
    ("theorem t : True := sorry\n", [1]),
    ("-- uses no axiom\ntheorem t : True := trivial\n", []),
    ("/-- Doc: never native_decide here. -/\ntheorem t : True := trivial\n", []),
    ("/-! Module doc\n  mentions axiom\n-/\naxiom a : False\n", [4]),
    ("/- outer /- nested axiom -/ still comment sorry -/\ndef x := 1\n", []),
    ('def s := "-- not a comment" ; theorem t : True := sorry\n', [1]),
    ('def s := "axiom in a string"\n', [1]),
    ("def c := '-'\ntheorem t : True := sorry -- trailing\n", [2]),
    ("theorem t' : True := by\n  trivial -- sorry later\n", []),
    ("macro_rules | `(x) => `(y)\n", [1]),
]


def main() -> None:
    bad = 0
    for src, want in CASES:
        with tempfile.TemporaryDirectory() as d:
            Path(d, "A.lean").write_text(src)
            Path(d, ".lake").mkdir()
            Path(d, ".lake", "B.lean").write_text("axiom ignored : False\n")
            r = subprocess.run([sys.executable, str(SCAN), PAT, d], capture_output=True, text=True)
            got = [int(ln.split(":")[1]) for ln in r.stdout.splitlines()]
            if got != want or r.returncode != (1 if want else 0):
                bad += 1
                print(
                    f"FAIL {src!r}: want {want}, got {got} (rc {r.returncode})\n"
                    f"{r.stdout}{r.stderr}"
                )
    with tempfile.TemporaryDirectory() as d:  # --exclude
        Path(d, "pinned").mkdir()
        Path(d, "pinned", "C.lean").write_text("theorem p : True := sorry\n")
        r = subprocess.run(
            [sys.executable, str(SCAN), PAT, d, "--exclude", "./pinned/C.lean"],
            capture_output=True,
            text=True,
        )
        if r.returncode != 0:
            bad += 1
            print(f"FAIL --exclude: rc {r.returncode}\n{r.stdout}")
    print("lean_scan: OK" if not bad else f"lean_scan: {bad} FAILED")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
