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

"""scripts/oracle_pin.py: the C++ language folder it records, from the environment.

No Lean and no compiler: the entry names a compiler that does not exist, which the pin records
as UNKNOWN rather than failing.
Run: python3 skills/code-proof/tests/test_oracle_pin.py
"""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

PIN = Path(__file__).resolve().parents[1] / "scripts" / "oracle_pin.py"


class CxxLang(unittest.TestCase):
    def rules_folder(self, **env: str) -> str:
        """The Languages/<folder> the overlay for a C++ entry names, under ENV."""
        with tempfile.TemporaryDirectory() as d:
            entry = Path(d) / "entry.json"
            args = ["no-such-cxx-compiler", "-std=c++20", "-c", "a.cpp"]
            entry.write_text(json.dumps({"directory": d, "file": "a.cpp", "arguments": args}))
            out = Path(d) / "out"
            out.mkdir()
            base = {k: v for k, v in os.environ.items() if not k.endswith("_CXX_LANG")}
            subprocess.run(
                [sys.executable, str(PIN), str(entry), str(out), "a", "Release"],
                env={**base, **env},
                capture_output=True,
                text=True,
                check=True,
            )
            text = (out / "oracle.overlay.toml").read_text()
            return text.split("Languages/", 1)[1].split("/", 1)[0]

    def test_default(self) -> None:
        self.assertEqual(self.rules_folder(), "Cpp")

    def test_code_proof_name(self) -> None:
        self.assertEqual(self.rules_folder(CODE_PROOF_CXX_LANG="Cxx"), "Cxx")

    def test_pre_rename_name_still_read(self) -> None:
        self.assertEqual(self.rules_folder(ANTONY_CXX_LANG="Cxx"), "Cxx")
        both = {"CODE_PROOF_CXX_LANG": "Cpp", "ANTONY_CXX_LANG": "Cxx"}
        self.assertEqual(self.rules_folder(**both), "Cpp")


if __name__ == "__main__":
    unittest.main()
