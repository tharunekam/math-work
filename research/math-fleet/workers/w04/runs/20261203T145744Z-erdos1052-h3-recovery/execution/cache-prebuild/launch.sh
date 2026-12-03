#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(cd "$here/../.." && pwd -P)
runtime="$work/lean-runtime"
source "$runtime/env.sh"
export GIT_OPTIONAL_LOCKS=0 GIT_NO_LAZY_FETCH=1 GIT_TERMINAL_PROMPT=0 GIT_ALLOW_PROTOCOL=file
unset OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES
if [[ "${1:-}" != --inside ]]; then
  [[ $# = 0 ]] || exit 2
  exec "$runtime/bin/runtime_lock.sh" exclusive "$runtime" -- bwrap --ro-bind / / \
    --bind "$OMA_FC/.lake/build" "$OMA_FC/.lake/build" \
    --bind "$OMA_FC/.lake/config" "$OMA_FC/.lake/config" \
    --bind "$TMPDIR" "$TMPDIR" --bind "$here" "$here" --dev /dev --proc /proc \
    --chdir "$OMA_FC" -- bash "$here/launch.sh" --inside
fi
[[ ! -e "$here/before.json" ]] || { echo 'This independent build attempt already has a receipt.' >&2; exit 3; }
python3 -B "$here/verify_modules.py" > "$here/before.json"
middle=OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
leaf=OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H2_R1
for stage in middle leaf; do
  if [[ $stage == middle ]]; then module=$middle; bound=3600; else module=$leaf; bound=1800; fi
  date -u '+%Y-%m-%dT%H:%M:%SZ' > "$here/$stage-started.utc"
  code=0
  timeout "$bound" lake build "$module" > "$here/$stage-build.log" 2>&1 || code=$?
  printf '%s\n' "$code" > "$here/$stage-exit.txt"
  date -u '+%Y-%m-%dT%H:%M:%SZ' > "$here/$stage-finished.utc"
  python3 -B "$here/verify_modules.py" "$here/before.json" > "$here/$stage-after.json"
  [[ $code == 0 ]] || exit "$code"
done
python3 -I -c 'import json,sys; assert json.load(open(sys.argv[1]))["completed_count"]==6' "$here/leaf-after.json"
