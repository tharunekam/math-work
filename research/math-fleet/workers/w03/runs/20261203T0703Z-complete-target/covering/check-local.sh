#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
out="$dir/private-build"
rt=/workspace/scratch/9b970b7031c0/lean-runtime
lock=/workspace/scratch/5e79e4361529/fleet-math-work/research/math-fleet/tools/runtime_lock.sh
export LEAN_PATH="$out:$(python - "$rt/formal" <<'PY'
import pathlib,sys
p=pathlib.Path(sys.argv[1]); print(':'.join([str(x/'.lake/build/lib/lean') for x in sorted((p/'.lake/packages').glob('*'))] + [str(p/'.lake/build/lib/lean')]))
PY
)"
cd "$dir"
exec bash "$lock" shared "$rt" -- bwrap --die-with-parent --ro-bind / / --dev-bind /dev /dev --proc /proc --tmpfs /tmp --bind "$out" "$out" "$rt/toolchain/bin/lean" -o "$out/${1%.lean}.olean" "$1"
