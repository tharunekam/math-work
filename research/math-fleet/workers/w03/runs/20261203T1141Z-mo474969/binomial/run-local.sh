#!/usr/bin/env bash
set -euo pipefail
proofdir=$(cd "$(dirname "$0")" && pwd)
runtime=/workspace/scratch/9b970b7031c0/lean-runtime
lock=/workspace/scratch/5e79e4361529/fleet-math-work/research/math-fleet/tools/runtime_lock.sh
export LEAN_PATH="$(python - "$runtime/formal" <<'PY'
import pathlib,sys
p=pathlib.Path(sys.argv[1]); print(':'.join([str(q/'.lake/build/lib/lean') for q in sorted((p/'.lake/packages').iterdir()) if q.is_dir()]+[str(p/'.lake/build/lib/lean')]))
PY
)"
cd "$proofdir"
exec bash "$lock" shared "$runtime" -- bwrap --die-with-parent --ro-bind / / --dev-bind /dev /dev --proc /proc --tmpfs /tmp "$runtime/toolchain/bin/lean" "$@"
