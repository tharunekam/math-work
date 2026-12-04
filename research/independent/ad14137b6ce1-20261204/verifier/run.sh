#!/usr/bin/env bash
set -euo pipefail

base_dir=$(cd "$(dirname "$0")" && pwd)
runtime_dir=/workspace/scratch/993f2fea07fd/lean-env
lock_script=/workspace/scratch/993f2fea07fd/resume-20261203T2156Z/tools/runtime_lock.sh

if [[ ${1:-} != --under-lock ]]; then
  exec bash "$lock_script" exclusive "$runtime_dir" -- bash "$0" --under-lock "$@"
fi
shift
source "$runtime_dir/env.sh"
export OMA_FC="$base_dir/fc" TMPDIR="$base_dir/tmp" GIT_OPTIONAL_LOCKS=0
unset LEAN_PATH LEAN_SRC_PATH OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_CHECK_GIT_SOURCE
cd "$base_dir/official"
python3 -I "$base_dir/verify-inputs.py"
case ${1:-} in
  check)
    [[ $# == 2 && $2 =~ ^proofs/[A-Za-z0-9_.\'-]+\.lean$ && -f $2 ]] ||
      { echo "Expected a staged proofs/<id>.lean" >&2; exit 2; }
    proof=$2
    run_dir=$(mktemp -d "$base_dir/results/check-XXXXXXXX")
    printf '%s\n' "$run_dir"
    sha256sum "$proof" > "$run_dir/source.sha256"
    bash tools/check.sh "$proof" "$run_dir/verdict.json" > "$run_dir/check.log" 2>&1 || {
      rc=$?
      [[ ! -s $run_dir/verdict.json ]] || cat "$run_dir/verdict.json"
      exit "$rc"
    }
    sha256sum --check "$run_dir/source.sha256" >&2
    cat "$run_dir/verdict.json"
    ;;
  import)
    [[ $# == 2 && $2 =~ ^(Mathlib|FormalConjectures(\.[A-Za-z0-9_]+)+|OMAStatements\.S_[A-Za-z0-9_]+|OMAReductions\.R_[A-Za-z0-9_]+)$ ]] ||
      { echo "Expected an exact official import module" >&2; exit 2; }
    module=$2
    [[ $module != Mathlib ]] || exit 0
    cd "$OMA_FC"
    case $module in
      OMAStatements.*|OMAReductions.*)
        lean --run "$base_dir/official/tools/oma_stage.lean" "$base_dir/official" "$module"
        ;;
    esac
    exec lake build "$module"
    ;;
  probe)
    [[ $# == 2 && $2 =~ ^[A-Za-z][A-Za-z0-9_]*$ ]] ||
      { echo "Expected the module name of scratch-modules/<module>.lean" >&2; exit 2; }
    module=$2
    source_dir="$base_dir/scratch-modules"
    [[ -f $source_dir/$module.lean ]] || { echo "Missing $module.lean" >&2; exit 2; }
    cd "$OMA_FC"
    exec lake env bash -c '
      export LEAN_PATH="$1/out${LEAN_PATH:+:$LEAN_PATH}"
      exec lean -R "$1" -o "$1/out/$2.olean" "$1/$2.lean"
    ' independent-probe "$source_dir" "$module"
    ;;
  *)
    echo "Usage: run.sh check proofs/<id>.lean | import <module> | probe <module>" >&2
    exit 2
    ;;
esac
