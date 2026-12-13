#!/usr/bin/env bash
set -euo pipefail
REV=c44e0c8ee63ca166450922a373c7409c5d26b00b
TARGET="${1:?usage: bash scripts/setup-mathlib.sh /absolute/path/to/mathlib4}"
command -v git >/dev/null
command -v elan >/dev/null || { echo 'Install elan first: https://github.com/leanprover/elan' >&2; exit 1; }
elan toolchain install leanprover/lean4:v4.19.0
if [[ ! -e "$TARGET" ]]; then
  mkdir -p "$TARGET"
  git -C "$TARGET" init
  git -C "$TARGET" remote add origin https://github.com/leanprover-community/mathlib4.git
  git -C "$TARGET" fetch --depth=1 origin "$REV"
  git -C "$TARGET" checkout --detach FETCH_HEAD
else
  test "$(git -C "$TARGET" rev-parse HEAD)" = "$REV" || { echo 'Existing checkout is not the required commit; choose a new directory.' >&2; exit 1; }
fi
cd "$TARGET"
test "$(git rev-parse HEAD)" = "$REV"
lean --version
lake exe cache get
