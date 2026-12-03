#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/.." && pwd -P)
ws=$(cd "$root/.." && pwd -P)
rt="$ws/lean-runtime"
source "$rt/env.sh"
if [[ $# == 0 ]]; then
  exec "$rt/bin/runtime_lock.sh" exclusive "$rt" -- bash "$here/launch.sh" --locked
fi
[[ $# == 1 && $1 == --locked && ! -e "$here/run" ]]
mkdir "$here/run"
out="$here/run"
export GIT_OPTIONAL_LOCKS=0 GIT_NO_LAZY_FETCH=1 GIT_TERMINAL_PROMPT=0 GIT_ALLOW_PROTOCOL=file
unset OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES
[[ $(sha256sum "$OMA_FC/lakefile.toml" | cut -d' ' -f1) == 94e8e9396fb97f4caddf22b62229cb1be95662aa5afec1345bd56694299e1a2c ]]
[[ $(cat "$root/cache-recovery-v2/run/default-cache-exit.txt") == 0 ]]
python3 -B "$here/verify_c2.py" > "$out/c2-source-binding-before.json"
python3 -B "$root/cache-prebuild/verify_modules.py" "$root/cache-recovery-v2/run/default-cache-after.json" > "$out/before.json"
python3 -I -c 'import json,sys;assert json.load(open(sys.argv[1]))["completed_count"] == 3' "$out/before.json"
module=OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H2_R1
code=0
python3 -B "$here/observe.py" "$out" bwrap --ro-bind / / \
  --bind "$OMA_FC/.lake/build" "$OMA_FC/.lake/build" \
  --bind "$OMA_FC/.lake/config" "$OMA_FC/.lake/config" --bind "$TMPDIR" "$TMPDIR" \
  --dev /dev --proc /proc --chdir "$OMA_FC" -- timeout 1800 lake build "$module" || code=$?
printf '%s\n' "$code" > "$out/exit-code.txt"
python3 -B "$root/cache-prebuild/verify_modules.py" "$out/before.json" > "$out/after.json"
python3 -B "$here/verify_c2.py" > "$out/c2-source-binding-after.json"
cmp "$out/c2-source-binding-before.json" "$out/c2-source-binding-after.json"
[[ $code == 0 ]] || exit "$code"
python3 -I -c 'import json,sys;assert json.load(open(sys.argv[1]))["completed_count"] == 6' "$out/after.json"
