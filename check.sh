#!/usr/bin/env bash
set -euo pipefail
SRC="$(cd "$(dirname "$0")" && pwd)"
cd "${MATHLIB_ROOT:?set to absolute Mathlib v4.19.0 checkout}"
test "$(git rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
export SRC OUT="${OUT:-$(mktemp -d)}"
mkdir -p "$OUT"
test -z "$(find "$OUT" -name '*.olean' -print -quit)"
lake env bash -c '
set -euo pipefail
export LEAN_PATH="$OUT:$PWD/.lake/build/lib/lean:$LEAN_PATH"
lean --version
while IFS= read -r m; do
 echo "Compiling $m"
 rel="${m//./\/}"
 mkdir -p "$OUT/$(dirname "$rel")"
 lean --root="$SRC/lean" -DwarningAsError=true -o "$OUT/$rel.olean" "$SRC/lean/$rel.lean"
done < "$SRC/order.txt"
while IFS= read -r m; do
 lean --root="$SRC" --run "$SRC/ReplayA07.lean" "$m"
done < "$SRC/order.txt"
'
