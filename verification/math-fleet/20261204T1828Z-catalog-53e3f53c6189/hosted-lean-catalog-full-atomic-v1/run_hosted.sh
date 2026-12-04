#!/usr/bin/env bash
# Hosted execution only. Local preparation does not run this file.
set -euo pipefail
umask 077
export GIT_NO_LAZY_FETCH=1 GIT_OPTIONAL_LOCKS=0 GIT_TERMINAL_PROMPT=0
export MATHLIB_NO_CACHE_ON_UPDATE=1

: "${GITHUB_WORKSPACE:?}"
: "${RUNNER_TEMP:?}"
: "${GITHUB_RUN_ID:?}"
: "${GITHUB_RUN_ATTEMPT:?}"
: "${PACKET:?}"

cd "$GITHUB_WORKSPACE"
packet="$GITHUB_WORKSPACE/evidence/$PACKET"
results="$GITHUB_WORKSPACE/results"
runtime="$RUNNER_TEMP/c3333-independent-lean-${GITHUB_RUN_ID}-${GITHUB_RUN_ATTEMPT}"
container="c3333-independent-lean-${GITHUB_RUN_ID}-${GITHUB_RUN_ATTEMPT}"
mkdir -p "$results" "$runtime"

# A private fresh runtime and Formal Conjectures checkout avoid shared mutable
# installations. Keep an exclusive descriptor lock throughout setup and compile.
# Never alter a pre-existing shared runtime or its lock file.
exec 9>"$runtime/exclusive-runtime.lock"
flock -n 9
printf '%s\n' "$runtime" > "$results/runtime-directory.txt"
printf '%s\n' 'job-private runtime; exclusive flock descriptor 9 held for whole execution' > "$results/runtime-lock.txt"

started=$SECONDS
deadline=$((started + 3900))
run_bounded() {
  local cap="$1"
  shift
  local remaining=$((deadline - SECONDS))
  if (( remaining <= 0 )); then
    printf '%s\n' 'Absolute 3900-second execution deadline reached' >&2
    return 124
  fi
  if (( remaining < cap )); then cap="$remaining"; fi
  timeout --signal=TERM --kill-after=15 "$cap" "$@"
}
on_exit() {
  local status=$?
  trap - EXIT
  docker rm -f "$container" >/dev/null 2>&1 || true
  printf '%s\n' "$status" > "$results/execution.exit"
  if [[ ! -f "$results/helper.exit" ]]; then
    printf '%s\n' 125 > "$results/helper.exit"
  fi
  exit "$status"
}
trap on_exit EXIT

# Recreate every individual-step proof and balanced group/root composition.
printf '%s  %s\n' 08a75da3d5a2ef58f2d72931063634e9514764c9db260814d472e9e5d3d98a49 "$packet/build_certificate.py" \
  | sha256sum --strict --check > "$results/generator-source-check.log"
archive_input="$GITHUB_WORKSPACE/evidence/verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/certificates/c3333-catalog-review.tar.gz"
printf '%s  %s\n' aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612 "$archive_input" \
  | sha256sum --strict --check > "$results/catalog-archive-check.log"
printf '%s  %s\n' b569fe4ee84bc1b3d0f8ef3dfa3ec692ef36c5a5939902de90623804232ae193 "$packet/build_atomic_certificate.py" \
  | sha256sum --strict --check > "$results/atomic-generator-source-check.log"
run_bounded 120 python3 -I "$packet/build_atomic_certificate.py" --archive "$archive_input" \
  --output "$runtime/generated" > "$results/generation-console.log" 2>&1
cp -- "$runtime/generated/"*.lean "$packet/derived/"
cp -- "$runtime/generated/GENERATION.json" "$packet/reference/generated-manifest.json"
cp -- "$archive_input" "$results/catalog-certificate-source.tar.gz"

printf '%s  %s\n' f855b781921816f15b56d4e7ed12c63b431ce7d8c1555d083b13c4273ced9d95 "$packet/fetch_previous.py" \
  | sha256sum --strict --check > "$results/artifact-fetcher-source-check.log"
run_bounded 180 python3 -I "$packet/fetch_previous.py" \
  --reference "$packet/reference/passed-probe-artifact-integrity.json" \
  --destination "$runtime/prior" --receipt "$results/reuse-download.json" \
  > "$results/reuse-download.console.log" 2>&1

run_bounded 60 python3 -I "$packet/run_full_atomic.py" prepare \
  --packet "$packet" --original "$GITHUB_WORKSPACE/original" \
  --formal "$GITHUB_WORKSPACE/formal" --canonical "$GITHUB_WORKSPACE/canonical" \
  --results "$results" --reuse "$runtime/prior" > "$results/prepare.log" 2>&1

archive="$runtime/lean-4.33.1-linux.tar.zst"
run_bounded 300 curl --fail --location --retry 2 --retry-max-time 240 \
  --connect-timeout 30 --max-time 240 --output "$archive" \
  https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst \
  > "$results/runtime-download.stdout.log" 2> "$results/runtime-download.stderr.log"
printf '%s  %s\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 "$archive" \
  | sha256sum --strict --check > "$results/lean-archive-check.log"
sha256sum "$archive" > "$results/lean-archive.sha256"
run_bounded 120 tar --zstd -xf "$archive" -C "$runtime"
rm -- "$archive"
toolchain="$runtime/lean-4.33.1-linux"
lean_bin="$toolchain/bin/lean"
export PATH="$toolchain/bin:$PATH"
run_bounded 15 "$lean_bin" --version | tee "$results/lean-version.txt"
grep -F 'version 4.33.1,' "$results/lean-version.txt"
grep -F 'commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6,' "$results/lean-version.txt"

cd "$GITHUB_WORKSPACE/formal"
run_bounded 1200 lake exe cache get Mathlib.Data.Nat.Bitwise > "$results/cache.log" 2>&1
printf '%s  %s\n' c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9 lake-manifest.json \
  | sha256sum --strict --check > "$results/manifest-after-cache.log"
while read -r name expected; do
  actual=$(git -C ".lake/packages/$name" rev-parse HEAD)
  test "$actual" = "$expected"
  printf '%s\t%s\n' "$name" "$actual" >> "$results/dependency-heads.tsv"
done < <(jq -r '.packages[] | [.name,.rev] | @tsv' lake-manifest.json)
# The pinned project statement is not imported by the concrete catalog refutation.
# It is preserved as source provenance; no statement object is needed.
cd "$GITHUB_WORKSPACE"

# Build an empty local container wrapper around the already installed host
# binaries. No image pull or network access is available to helper compilation.
rootfs="$runtime/container-rootfs"
mkdir -p "$rootfs"/{usr,etc,tmp,out,packet}
for name in bin sbin lib lib64; do ln -s "usr/$name" "$rootfs/$name"; done
tar -C "$rootfs" -cf "$runtime/rootfs.tar" .
run_bounded 30 docker import "$runtime/rootfs.tar" "$container:local" > "$results/container-image-id.txt"
compile_budget=$((deadline - SECONDS - 180))
if (( compile_budget > 3000 )); then compile_budget=3000; fi
if (( compile_budget <= 240 )); then
  printf '%s\n' 'Insufficient time for bounded compilation and reserved audits' >&2
  exit 124
fi
helper_cap=$((compile_budget + 30))
printf '%s\n' "$compile_budget" > "$results/actual-compiler-budget-seconds.txt"
helper_rc=0
set +e
run_bounded "$helper_cap" docker run --rm --name "$container" --network none --read-only \
  --cap-drop ALL --security-opt no-new-privileges --pids-limit 256 --memory 6g --cpus 2 \
  --user "$(id -u):$(id -g)" --tmpfs /tmp:rw,nosuid,nodev,size=512m,mode=1777 \
  -v /usr:/usr:ro -v /etc/ld.so.cache:/etc/ld.so.cache:ro \
  -v "$toolchain:$toolchain:ro" -v "$packet:/packet:ro" -v "$runtime/prior:/prior:ro" \
  -v "$GITHUB_WORKSPACE/formal:$GITHUB_WORKSPACE/formal:ro" -v "$results:/out:rw" \
  -e LANG=C.UTF-8 -e PATH="$toolchain/bin:/usr/bin:/bin" \
  -e GIT_NO_LAZY_FETCH=1 -e GIT_OPTIONAL_LOCKS=0 -e GIT_TERMINAL_PROMPT=0 \
  -w /out "$container:local" python3 -I /packet/run_full_atomic.py compile \
  --packet /packet --formal "$GITHUB_WORKSPACE/formal" --output /out --lean "$lean_bin" \
  --reuse /prior --budget-seconds "$compile_budget" \
  2>&1 | tee "$results/compile-console.log"
helper_statuses=("${PIPESTATUS[@]}")
helper_rc="${helper_statuses[0]}"
if [[ "$helper_rc" = 0 && "${helper_statuses[1]}" != 0 ]]; then helper_rc="${helper_statuses[1]}"; fi
set -e
printf '%s\n' "$helper_rc" > "$results/helper.exit"

run_bounded 60 python3 -I "$packet/run_full_atomic.py" postcheck \
  --packet "$packet" --canonical "$GITHUB_WORKSPACE/canonical" \
  --formal "$GITHUB_WORKSPACE/formal" --results "$results" --reuse "$runtime/prior" \
  > "$results/postcheck.log" 2>&1
run_bounded 60 python3 -I "$packet/run_full_atomic.py" receipt \
  --packet "$packet" --results "$results" --exit-code "$helper_rc" \
  > "$results/receipt.stdout.log" 2> "$results/receipt.stderr.log"
test "$helper_rc" = 0
