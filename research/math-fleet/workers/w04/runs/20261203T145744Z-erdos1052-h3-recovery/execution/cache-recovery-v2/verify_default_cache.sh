#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/.." && pwd -P)
ws=$(cd "$root/.." && pwd -P)
rt="$ws/lean-runtime"
source "$rt/env.sh"
if [[ $# == 0 ]]; then
  exec "$rt/bin/runtime_lock.sh" exclusive "$rt" -- bash "$here/verify_default_cache.sh" --locked
fi
[[ $# == 1 && $1 == --locked ]]
out="$here/run"
[[ $(cat "$out/exit-code.txt") == 0 && ! -e "$out/default-cache-exit.txt" ]]
export GIT_OPTIONAL_LOCKS=0 GIT_NO_LAZY_FETCH=1 GIT_TERMINAL_PROMPT=0 GIT_ALLOW_PROTOCOL=file
unset OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES
[[ $(sha256sum "$OMA_FC/lakefile.toml" | cut -d' ' -f1) == 94e8e9396fb97f4caddf22b62229cb1be95662aa5afec1345bd56694299e1a2c ]]
python3 -B "$root/cache-prebuild/verify_modules.py" "$out/after.json" > "$out/default-cache-before.json"
date -u '+%Y-%m-%dT%H:%M:%SZ' > "$out/default-cache-started.utc"
code=0
bwrap --ro-bind / / --bind "$TMPDIR" "$TMPDIR" --dev /dev --proc /proc --chdir "$OMA_FC" -- \
  timeout 180 lake --no-build build OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 > "$out/default-cache.log" 2>&1 || code=$?
date -u '+%Y-%m-%dT%H:%M:%SZ' > "$out/default-cache-finished.utc"
printf '%s\n' "$code" > "$out/default-cache-exit.txt"
python3 -B "$root/cache-prebuild/verify_modules.py" "$out/default-cache-before.json" > "$out/default-cache-after.json"
exit "$code"
