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

# Install the code-proof skill by copying skills/code-proof into the Agent Skills directories.
# Usage: install.sh
# Copies made (the skill folder is self-contained, so each copy works on its own):
#   ~/.agents/skills/code-proof   (pi, Codex and other Agent Skills harnesses)
#   ~/.claude/skills/code-proof   (Claude Code)
# Re-running it replaces an earlier install of this skill (a folder whose SKILL.md names
# code-proof); it refuses to touch anything else. An install from before the rename
# (~/.agents/skills/antony, ~/.claude/skills/antony, SKILL.md naming antony) is removed.
# Other routes (README.md, Install): `npx skills add`, `gh skill install`, Claude Code's /plugin.
set -euo pipefail
repo="$(cd "$(dirname "$0")" && pwd)"
skill="$repo/skills/code-proof"
[[ $# -eq 0 ]] || {
  echo "usage: install.sh" >&2
  exit 2
}
[[ -f "$skill/SKILL.md" && -f "$skill/semantics/lakefile.toml" && -f "$skill/proofcert/verifier/lakefile.toml" ]] || {
  echo "install: $skill is not a complete code-proof skill folder; use a complete clone or archive" >&2
  exit 1
}

targets=("$HOME/.agents/skills/code-proof" "$HOME/.claude/skills/code-proof")
names() { [[ -f "$1/SKILL.md" ]] && grep -qx "name: $2" "$1/SKILL.md"; } # names DIR SKILL
# Check every target first, so a refusal leaves nothing half installed.
for t in "${targets[@]}"; do
  if [[ -L "$t" ]]; then
    continue # an old link-based install: replaced below
  elif [[ -e "$t" ]] && ! names "$t" code-proof; then
    echo "install: $t exists and is not a code-proof skill; move it away first" >&2
    exit 1
  fi
done
for t in "${targets[@]}"; do
  mkdir -p "$(dirname "$t")"
  rm -rf "$t"
  cp -R "$skill" "$t"
  echo "  $t"
done
# The same skill under its name before the rename, so that agents see it once.
for old in "$HOME/.agents/skills/antony" "$HOME/.claude/skills/antony"; do
  if names "$old" antony && [[ -f "$old/breeze/BREEZE.md" ]]; then
    rm -rf "$old"
    echo "  removed $old (the skill's name before the rename)"
  fi
done
echo "install: done. Ask your agent to use the code-proof skill; its preflight checks the rest."
