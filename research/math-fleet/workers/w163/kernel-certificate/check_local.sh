#!/bin/sh
# Set LEAN to the Lean 4.33.1 executable from the project pin.
set -eu
: "${LEAN:=lean}"
cd "$(dirname "$0")"
case "$("$LEAN" --version)" in
  *4.33.1*819816b2e0a3bf405af45ae5c7af2491d8f5bee6*) ;;
  *) echo "This checker expects the project-pinned Lean 4.33.1" >&2; exit 1 ;;
esac
export LEAN_PATH="$PWD"
"$LEAN" -M650 -j1 -o FiniteSix.olean FiniteSix.lean
if [ "$#" -eq 0 ]; then set -- 19 31; fi
for n in "$@"; do
  output="Witness$n.lean"
  python3 make_witness.py "../parity/p${n}k6.json" | cmp - "$output"
  "$LEAN" -M1000 -j1 "$output"
done
