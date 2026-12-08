#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$H1_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
canonical="$PWD/canonical"
formal="$PWD/formal"
result="$PWD/result"
file=proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H1.lean
lean --version > "$result/lean-version.txt"
cd "$canonical"
git diff --exit-code HEAD
sha256sum "$file" > "$result/proof.sha256"
printf 'OMA_FC=%q BASH_XTRACEFD=3 bash -x tools/check.sh %q %q 3>%q >%q 2>%q\n' "$formal" "$file" "$result/verdict.json" "$result/stock-full.trace" "$result/stdout.log" "$result/stderr.log" > "$result/command.txt"
rc=0
OMA_FC="$formal" BASH_XTRACEFD=3 bash -x tools/check.sh "$file" "$result/verdict.json" 3>"$result/stock-full.trace" >"$result/stdout.log" 2>"$result/stderr.log" || rc=$?
printf '%d\n' "$rc" > "$result/exit-code.txt"
cat "$result/stdout.log" "$result/stderr.log"
if test -s "$result/verdict.json"; then cat "$result/verdict.json"; fi
python3 -I - "$result" <<'PY'
import json, re, shlex, sys
from pathlib import Path
root = Path(sys.argv[1])
trace = (root / 'stock-full.trace').read_text(encoding='utf-8', errors='replace')
match = re.search(r'^\+ MSGS=(.*?)\n\+ RC=\d+\s*$', trace, re.MULTILINE | re.DOTALL)
if match:
    messages, = shlex.split(match[1])
    (root / 'compiler.jsonl').write_bytes((messages + '\n').encode('utf-8'))
    for line in messages.splitlines():
        try:
            m = json.loads(line)
        except ValueError:
            continue
        if m.get('severity') == 'error':
            print(f"{m.get('fileName')}:{m['pos']['line']}:{m['pos']['column']}: {m['data']}")
PY
test "$rc" -eq 0
python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d["ok"] and d["verdict"]=="accepted" and d["type"]=="step" and d["file"]==sys.argv[2] and d["theorem"]=="OMA.solution" and d["target"]=="OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1.H1" and not d["errors"]' "$result/verdict.json" "$file"
