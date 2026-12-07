#!/usr/bin/env bash
set -euo pipefail
evidence=$(cd "$1" && pwd)
out=$2
target=$3
mkdir -p "$out"
out=$(cd "$out" && pwd)
src="$out/src"
mkdir -p "$src" "$out/integers" "$out/build"
cp "$evidence"/*.lean "$src/"
cat "$evidence"/menus/coordinate-menus.xz.part-* | xz -dc > "$out/coordinate-menus.txt"
printf '%s  %s\n' 62f41573992e28e937c6f07127bcd2317f6b735deea88cf8164561038e1e63e6 "$out/coordinate-menus.txt" | sha256sum -c -
g++ -O3 -std=c++17 -Wall -Wextra -Werror "$evidence/all_menu_trial.cpp" -lgmpxx -lgmp -o "$out/certify-menu"
"$out/certify-menu" "$out/coordinate-menus.txt" "$out/integers"
python3 "$evidence/emit_global_invert.py" "$out/integers" "$src"
case "$target" in
  SunGlobalInverseIdentity) ;;
  SunCompleteBelowExtremum|SunCompleteSquareRange)
    python3 "$evidence/emit_factorial_relation.py" "$src"
    python3 "$evidence/emit_mask_dictionary.py" "$out/coordinate-menus.txt" "$src"
    if [[ "$target" == SunCompleteBelowExtremum ]]; then
      python3 "$evidence/emit_below_extremum.py" "$evidence/below-only-distance.json" "$src"
    else
      python3 "$evidence/emit_menu_product_tree.py" "$out/coordinate-menus.txt" "$src"
      python3 "$evidence/emit_registered_ranges.py" "$out/coordinate-menus.txt" "$src/dictionary-data.json" "$src"
      python3 "$evidence/emit_shell_assembly.py" "$out/coordinate-menus.txt" "$src"
    fi
    ;;
  *) echo "Unrecognized verification target $target" >&2; exit 2 ;;
esac
python3 "$evidence/replay_native.py" "$src" "$out/build" "$target"
python3 - "$out/build" "$target" <<'PY'
from pathlib import Path
import json,sys
receipts=Path(sys.argv[1])
target=json.loads((receipts/(sys.argv[2]+".receipt.json")).read_bytes())
assert target["exit"]==0 and target["stdout"] and "sorryAx" not in target["stdout"]
print(target["stdout"],end="")
PY
