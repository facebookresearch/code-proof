#!/usr/bin/env -S uv run --script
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
# requires-python = ">=3.11"
# dependencies = [
#   "ruff==0.16.5",
#   "ty==0.0.77",
# ]
# ///

"""Lint, format-check and typecheck the repository's Python.

Runs `ruff check` and `ruff format --check` on the Python of PATHS (ruff.toml), and `ty check`
on skills/code-proof/scripts/, tests/ and this file (strict, ty.toml). Where the skill ships
inside the semantics repository, whose root holds other Python, PATHS keeps to the skill's own.

The tool versions are pinned in the PEP 723 header above and the lock beside this file, so a
checker cannot change its verdict between machines. Run it with uv:

    tools/lint.py              # or: uv run --script tools/lint.py
    tools/lint.py --fix        # apply ruff's fixes and its formatting first

Without uv, any python3 that has ruff and ty of these versions installed runs it too.
Exit 0 when every check passes, 1 when one fails, 3 when the checkers are not installed (the
tree was not checked; that is not a failure).
"""

import argparse
import importlib.util
import subprocess
import sys
from pathlib import Path
from typing import Final

ROOT: Final = Path(__file__).resolve().parent.parent
UNAVAILABLE: Final = 3
#: What ruff checks; a path that does not exist is skipped.
PATHS: Final = (
    "skills",
    "tools/lint.py",
)


def run(*command: str) -> int:
    """Run a checker module of this interpreter at the repository root; its exit status."""
    print("+", " ".join(command), flush=True)
    return subprocess.run([sys.executable, "-m", *command], cwd=ROOT, check=False).returncode


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    parser.add_argument("--fix", action="store_true", help="apply ruff's fixes and formatting")
    arguments = parser.parse_args()
    missing = [tool for tool in ("ruff", "ty") if importlib.util.find_spec(tool) is None]
    if missing:
        print(
            f"lint: {' and '.join(missing)} not installed for {sys.executable}; run "
            "`uv run --script tools/lint.py`. The tree was NOT checked.",
            file=sys.stderr,
        )
        return UNAVAILABLE
    paths = [path for path in PATHS if (ROOT / path).exists()]
    if arguments.fix:
        run("ruff", "check", "--fix", "-q", *paths)
        run("ruff", "format", "-q", *paths)
    failed = [
        command[0] + " " + command[1]
        for command in (
            ("ruff", "check", *paths),
            ("ruff", "format", "--check", *paths),
            ("ty", "check"),
        )
        if run(*command) != 0
    ]
    if failed:
        print(f"lint: failed: {'; '.join(failed)}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
