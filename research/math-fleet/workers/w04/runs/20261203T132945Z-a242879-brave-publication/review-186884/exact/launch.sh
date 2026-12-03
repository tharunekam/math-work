#!/usr/bin/env bash
set -euo pipefail
evidence=$(cd "$(dirname "$0")" && pwd -P)
checkout="$evidence/checkout"
ws=$(cd "$evidence/../../.." && pwd -P)
runtime="$ws/lean-runtime"
source "$runtime/env.sh"
unset OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES
export GIT_NO_LAZY_FETCH=1 GIT_OPTIONAL_LOCKS=0 GIT_TERMINAL_PROMPT=0 GIT_ALLOW_PROTOCOL=file
args=("$checkout" proofs/oeis-a242879.R1.H1.lean foreign-check-v1
      b049f8f3c6750883adb4b5b022f0c53688ea442303a7f6f64ad9e6d6ac22d153
      f82de0cdeadff3745ab750c400192dcad3193eb4)
mounts=(--ro-bind / / --bind "$runtime" "$runtime" --bind "$checkout" "$checkout")
for name in .git tools data proofs statements reductions; do
  mounts+=(--ro-bind "$checkout/$name" "$checkout/$name")
done
cmd=(bwrap "${mounts[@]}" --dev /dev --proc /proc -- python3 -B "$evidence/run_foreign_bound.py" "${args[@]}")
case "${1:-}" in
  preflight) exec "${cmd[@]}" --preflight-only ;;
  run) exec "$runtime/bin/runtime_lock.sh" exclusive "$runtime" -- "${cmd[@]}" ;;
  *) echo 'Supply preflight (read-only) or run (exclusive compiler).' >&2; exit 2 ;;
esac
