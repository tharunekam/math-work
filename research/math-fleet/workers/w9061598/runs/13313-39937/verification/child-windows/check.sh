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
cd "$canonical"
git diff --exit-code HEAD
all=0
while IFS= read -r file; do
    folder="$result/$(basename "$file" .lean)"
    mkdir -p "$folder"
    char=$(sha256sum "$file")
    printf '%s\n' "$char" > "$folder/proof.sha256"
    printf 'OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$file" "$folder/verdict.json" > "$folder/command.txt"
    rc=0
    OMA_FC="$formal" bash tools/check.sh "$file" "$folder/verdict.json" >"$folder/stdout.log" 2>"$folder/stderr.log" || rc=$?
    printf '%d\n' "$rc" >"$folder/exit.txt"
    cat "$folder/stdout.log" "$folder/stderr.log"
    test ! -s "$folder/verdict.json" || cat "$folder/verdict.json"
    if [ "$rc" != 0 ] || ! python3 -I -c 'import json,sys; z=json.load(open(sys.argv[1])); assert z["verdict"]=="accepted" and z["file"]==sys.argv[2] and not z.get("errors")' "$folder/verdict.json" "$file"; then all=1; fi
done <"$result/paths.txt"
exit "$all"
