#!/usr/bin/env bash
set -euo pipefail
[[ $# == 2 ]] || { echo 'Usage: check-proof.sh proofs/<target>.lean /absolute/verdict.json' >&2; exit 2; }
proof_path=$1
verdict_path=$(realpath -m "$2")
script_dir=$(cd "$(dirname "$0")" && pwd)
runtime_dir=/workspace/scratch/993f2fea07fd/lean-env
lock_script=/workspace/scratch/993f2fea07fd/resume-20261203T2156Z/tools/runtime_lock.sh
source "$runtime_dir/env.sh"
cd "$script_dir/official"
python3 -I - "$proof_path" <<'PY'
import runpy
import sys
from pathlib import Path

path = sys.argv[1]
tools = runpy.run_path("tools/proof_checkout.py")
prerequisites = tools["lint_prerequisites"](path)
if not Path(path).is_file():
    raise SystemExit(f"Missing checked candidate {path}")
tools["restore"](prerequisites, "HEAD")
PY
export OMA_CHECK_GIT_SOURCE=1
exec bash "$lock_script" exclusive "$runtime_dir" -- bash tools/check.sh "$proof_path" "$verdict_path"
