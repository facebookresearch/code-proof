#!/usr/bin/env bash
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

# The code-proof skill's checks, run from the repository root: what .github/workflows/skill.yml
# runs, so a local run and CI cannot drift apart.
#
# Usage: ci/check-skill.sh [--no-lean]
#   --no-lean  skip the steps that need elan (lake build of breeze/lean, the breeze examples
#              and the breeze checker tests)
#
# Needs bash, python3 (3.11+), shellcheck and uv; elan unless --no-lean. Exits non-zero on the
# first failing step.
set -euo pipefail
shopt -s nullglob

lean=1
for a in "$@"; do
  case $a in
    --no-lean) lean=0 ;;
    *)
      echo "usage: ci/check-skill.sh [--no-lean]" >&2
      exit 2
      ;;
  esac
done
cd "$(dirname "$0")/.."

step() { printf '\n== %s\n' "$*"; }

step "self-contained: no symlink, one SKILL.md, the vendored parts present"
links=$(find . -type l -not -path './.git/*')
[[ -z $links ]] || {
  echo "symlinks: $links"
  exit 1
}
[[ $(find . -name SKILL.md -not -path './.git/*') == ./skills/code-proof/SKILL.md ]]
test -f skills/code-proof/semantics/lakefile.toml
test -f skills/code-proof/proofcert/verifier/lakefile.toml
test -f skills/code-proof/references/progress-visuals.md
test -f skills/code-proof/PINS.toml

step "shellcheck"
F=(install.sh ci/check-skill.sh skills/code-proof/scripts/*.sh skills/code-proof/templates/project/check.sh)
shellcheck -x "${F[@]}"

step "ruff check, ruff format --check, ty check"
uv run --script tools/lint.py

step "unit tests"
python3 skills/code-proof/breeze/bin/test_breeze_check_order.py
python3 skills/code-proof/tests/test_lean_scan.py
python3 skills/code-proof/tests/test_memguard.py
python3 skills/code-proof/tests/test_frontmatter.py
python3 skills/code-proof/tests/test_memory_budget.py
python3 skills/code-proof/tests/test_scope_note.py
python3 skills/code-proof/tests/test_status_shell.py
python3 skills/code-proof/tests/test_trust.py
python3 skills/code-proof/breeze/bin/test_difftest_compare.py
python3 skills/code-proof/tests/test_preflight_launcher.py
python3 skills/code-proof/tests/test_preflight.py
python3 skills/code-proof/tests/test_pin_check.py
python3 skills/code-proof/tests/test_oracle_pin.py
# muta-assist's tests name seed programs relative to the semantics directory, so they run there.
(cd skills/code-proof/semantics && python3 tools/muta_assist_operators_test.py &&
  python3 tools/muta_assist_test.py && python3 tools/muta_assist_audit_test.py)

if [[ $lean == 1 ]]; then
  step "lake build (skills/code-proof/breeze/lean)"
  (cd skills/code-proof/breeze/lean && lake build && lake build LHL LHLConc BreezeSc)
  step "breeze examples"
  python3 skills/code-proof/breeze/bin/check_examples.py
  step "breeze checker tests"
  python3 skills/code-proof/breeze/bin/test_breeze_check.py
fi

printf '\ncheck-skill: OK%s\n' "$([[ $lean == 1 ]] || echo ' (without the Lean steps)')"
