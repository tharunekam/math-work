#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
out=${1:-"$here/build"}
mkdir -p "$out"
out=$(CDPATH= cd -- "$out" && pwd)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
bin=${LEAN_BIN:-lean}
"$bin" --version
for source in "$here"/Palette432Masks.lean "$here"/Palette432Part*.lean "$here"/Palette432Rows.lean "$here"/Palette432Dispatch.lean; do
  module=$(basename "$source" .lean)
  "$bin" -j1 --root="$here" -o "$out/$module.olean" "$source"
done
printf '%s\n' 'import Palette432Dispatch' '#print axioms Erickson432.dispatch' | "$bin" -j1 --stdin
