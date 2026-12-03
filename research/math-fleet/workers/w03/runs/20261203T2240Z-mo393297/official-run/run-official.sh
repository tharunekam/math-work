#!/usr/bin/env bash
set -euo pipefail
run_root=$(cd "$(dirname "$0")" && pwd)
problem_root=$(dirname "$run_root")
repo="$problem_root/official-checker"
runtime=/workspace/scratch/993f2fea07fd/lean-env
fc_source="$runtime/formal-conjectures"
lock_script="$problem_root/../runtime-readiness/runtime_lock.sh"
out=$(mktemp -d "$run_root/check-XXXXXXXX")
mkdir -p "$out/fc/.lake/packages"
printf 'Run directory %s\n' "$out"
cmp "$problem_root/proofs/mo-393297.lean" "$repo/proofs/mo-393297.lean"
cmp "$problem_root/OMAStatements/S_mo_393297.lean" "$repo/statements/mo-393297.lean"
sha256sum "$repo/proofs/mo-393297.lean" "$repo/statements/mo-393297.lean" > "$out/inputs.sha256"
set +e
bash "$lock_script" exclusive "$runtime" -- \
  unshare -Urn -- bwrap --die-with-parent --clearenv \
  --ro-bind / / --dev /dev --tmpfs /tmp \
  --bind "$out" "$out" \
  --ro-bind "$fc_source/.lake/packages" "$out/fc/.lake/packages" \
  --chdir "$repo" \
  --setenv PATH "$runtime/lean-4.33.1-linux/bin:/usr/bin:/bin" \
  --setenv LANG C.UTF-8 --setenv HOME /tmp --setenv TMPDIR /tmp \
  --setenv XDG_CACHE_HOME /tmp/cache --setenv LAKE_NO_CACHE true \
  --setenv GIT_ALLOW_PROTOCOL file --setenv GIT_NO_LAZY_FETCH 1 \
  --setenv OMA_FC_TEMPLATE "$fc_source" --setenv OMA_FC "$out/fc" \
  bash tools/check.sh proofs/mo-393297.lean "$out/verdict.json" > "$out/check.log" 2>&1
rc=$?
set -e
printf '%s\n' "$rc" > "$out/exit-code.txt"
if [[ -s "$out/verdict.json" ]]; then cat "$out/verdict.json"; fi
exit "$rc"
