#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean="${LEAN:-lean}"
"$lean" --version
for module in Generic Masks0 Cells0_0 G0 Masks1 Cells1_0 Cells1_1 Cells1_2 Cells1_3 G1 Masks2 Cells2_0 Cells2_1 Cells2_2 Cells2_3 G2 Masks3 Cells3_0 Cells3_1 Cells3_2 Cells3_3 G3 Masks4 Cells4_0 Cells4_1 Cells4_2 Cells4_3 G4 Masks5 Cells5_0 Cells5_1 Cells5_2 Cells5_3 G5 Masks6 Cells6_0 Cells6_1 Cells6_2 Cells6_3 G6 Masks7 Cells7_0 Cells7_1 Cells7_2 Cells7_3 G7 Masks8 Cells8_0 Cells8_1 Cells8_2 Cells8_3 G8 Masks9 Cells9_0 Cells9_1 Cells9_2 Cells9_3 G9 Masks10 Cells10_0 G10 Answer; do
  "$lean" -j1 -M460 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
