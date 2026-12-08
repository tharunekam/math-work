#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$E1052_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
canonical="$PWD/canonical"
formal="$PWD/formal"
result="$PWD/result"
module='OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1'
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
cd "$formal"
mkdir -p OMAReductions
python3 -I - <<'PY'
from pathlib import Path
p=Path("lakefile.toml")
if 'name = "OMAReductions"' not in p.read_text():
    with p.open("a",encoding="utf-8",newline="\n") as out:
        out.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
PY
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" >"$result/stage.log" 2>&1
lake build "$module" >"$result/prerequisite-build.log" 2>&1 || { tail -100 "$result/prerequisite-build.log"; exit 2; }
lean --version > "$result/lean-version.txt"
# This short pilot preserves all numeric/proof declarations through the second order
# certificate. The two canonical module verdicts below are independent.
first=$(head -n1 "$result/paths.txt")
python3 -I - "$canonical/$first" "$result/PartialOrderPilot.lean" <<'PY'
from pathlib import Path
import sys
source=Path(sys.argv[1]).read_text(encoding="utf-8")
left=source.index("namespace E1052FiveRank")
right=source.index("private theorem prime_595163623")
pilot="import Mathlib\n\n"+source[left:right]+"\n#print axioms square_root_order\n#print axioms prime_1642657\n#print axioms prime_10948139\nend E1052FiveRank\n"
Path(sys.argv[2]).write_bytes(pilot.encode())
PY
pilotrc=0
timeout 300 lake env lean -DwarningAsError=true "$result/PartialOrderPilot.lean" >"$result/partial-order-pilot.log" 2>&1 || pilotrc=$?
printf '%d\n' "$pilotrc" > "$result/partial-order-pilot.exit"
cat "$result/partial-order-pilot.log"
cd "$canonical"
git diff --exit-code HEAD
all=0
while IFS= read -r file; do
    folder="$result/$(basename "$file" .lean)"
    mkdir -p "$folder"
    char=$(sha256sum "$file")
    printf '%s\n' "$char" > "$folder/proof.sha256"
    printf 'OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$file" "$folder/verdict.json" > "$folder/command.txt"
    date -u +%FT%TZ > "$folder/started-at.txt"
    rc=0
    OMA_FC="$formal" bash tools/check.sh "$file" "$folder/verdict.json" >"$folder/stdout.log" 2>"$folder/stderr.log" || rc=$?
    date -u +%FT%TZ > "$folder/finished-at.txt"
    printf '%d\n' "$rc" >"$folder/exit.txt"
    cat "$folder/stdout.log" "$folder/stderr.log"
    test ! -s "$folder/verdict.json" || cat "$folder/verdict.json"
    if [ "$rc" != 0 ] || ! python3 -I -c 'import json,sys; z=json.load(open(sys.argv[1])); assert z["verdict"]=="accepted" and z["file"]==sys.argv[2] and not z.get("errors")' "$folder/verdict.json" "$file"; then all=1; fi
done <"$result/paths.txt"
exit "$all"
