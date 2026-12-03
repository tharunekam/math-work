#!/usr/bin/env bash
set -eu
root=/workspace/scratch/993f2fea07fd/lean-env
lock=/workspace/scratch/993f2fea07fd/resume-20261203T2156Z/tools/runtime_lock.sh
src="$(realpath "$1")"
outdir="$(dirname "$src")"
source "$root/env.sh"
export TMPDIR="$outdir/tmp"
mkdir -p "$TMPDIR"
cd "$OMA_FC"
exec bash "$lock" shared "$root" -- timeout 60s lake env lean -s 32768 "$src"
