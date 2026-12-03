#!/usr/bin/env bash
set -euo pipefail
evidence=$(cd "$(dirname "$0")" && pwd -P)
checkout="$evidence/checkout"
ws=$(cd "$evidence/../.." && pwd -P)
runtime="$ws/lean-runtime"
source "$runtime/env.sh"
unset OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES
export GIT_NO_LAZY_FETCH=1 GIT_OPTIONAL_LOCKS=0 GIT_TERMINAL_PROMPT=0 GIT_ALLOW_PROTOCOL=file
args=("$checkout" proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3.lean local-c2-attempt1
      c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360
      c70e934a2b4605746b8c467079ff16b3a13d48e2)
mounts=(--ro-bind / / --bind "$runtime" "$runtime" --bind "$checkout" "$checkout")
for name in .git tools data proofs statements reductions; do
  mounts+=(--ro-bind "$checkout/$name" "$checkout/$name")
done
cmd=(bwrap "${mounts[@]}" --dev /dev --proc /proc -- python3 -B "$evidence/run_bound.py" "${args[@]}")
case "${1:-}" in
  preflight) exec "${cmd[@]}" --preflight-only ;;
  run) exec "$runtime/bin/runtime_lock.sh" exclusive "$runtime" -- "${cmd[@]}" ;;
  *) echo 'Supply preflight (read-only) or run (exclusive compiler).' >&2; exit 2 ;;
esac
