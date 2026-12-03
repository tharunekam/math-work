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
[[ $# == 1 && $1 == --locked ]] || exit 2
export GIT_OPTIONAL_LOCKS=0 GIT_NO_LAZY_FETCH=1 GIT_TERMINAL_PROMPT=0 GIT_ALLOW_PROTOCOL=file
unset OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES
[[ ! -e "$here/run" ]] || { echo 'The v2 diagnostic already has a run directory.' >&2; exit 3; }
mkdir "$here/run"
python3 -B "$root/cache-prebuild/verify_modules.py" "$root/cache-prebuild/middle-after.json" > "$here/run/before.json"
[[ $(sha256sum "$OMA_FC/lakefile.toml" | cut -d' ' -f1) == 94e8e9396fb97f4caddf22b62229cb1be95662aa5afec1345bd56694299e1a2c ]]
[[ $(sha256sum "$here/resource-only-lakefile.toml" | cut -d' ' -f1) == 724e6da10c83c1ee13dba32b624516100a955895722f8e8ecc8fd423b976acc8 ]]
cp -a "$OMA_FC/.lake/config" "$here/run/private-config"
module=OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
code=0
python3 -B "$here/observe.py" "$here/run" bwrap --ro-bind / / \
  --bind "$OMA_FC/.lake/build" "$OMA_FC/.lake/build" \
  --bind "$here/run/private-config" "$OMA_FC/.lake/config" --bind "$TMPDIR" "$TMPDIR" \
  --ro-bind "$here/resource-only-lakefile.toml" "$OMA_FC/lakefile.toml" \
  --dev /dev --proc /proc --chdir "$OMA_FC" -- timeout 3600 lake -v build "$module" || code=$?
printf '%s\n' "$code" > "$here/run/exit-code.txt"
python3 -B "$root/cache-prebuild/verify_modules.py" "$here/run/before.json" > "$here/run/after.json"
[[ $code == 0 ]] || exit "$code"
python3 -I -c 'import json,sys;assert json.load(open(sys.argv[1]))["completed_count"] == 3' "$here/run/after.json"
