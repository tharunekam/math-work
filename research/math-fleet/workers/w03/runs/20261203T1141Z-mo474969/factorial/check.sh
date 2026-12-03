#!/usr/bin/env bash
set -euo pipefail
runtime=/workspace/scratch/9b970b7031c0/lean-runtime
lock=/workspace/scratch/5e79e4361529/fleet-math-work/research/math-fleet/tools/runtime_lock.sh
export LEAN_PATH="$(python - "$runtime/formal" <<'PY'
import pathlib, sys
p=pathlib.Path(sys.argv[1])
print(':'.join(str(v/'.lake/build/lib/lean') for v in sorted((p/'.lake/packages').iterdir()) if v.is_dir())+':'+str(p/'.lake/build/lib/lean'))
PY
)"
bash "$lock" shared "$runtime" -- "$runtime/toolchain/bin/lean" "$@"
