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
deadline=$((started + 3300))
run_bounded() {
  local cap="$1"
  shift
  local remaining=$((deadline - SECONDS))
  if (( remaining <= 0 )); then
    printf '%s\n' 'Absolute 3300-second execution deadline reached' >&2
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

# Recreate the exact previously accepted input table from the pinned archive.
printf '%s  %s\n' 08a75da3d5a2ef58f2d72931063634e9514764c9db260814d472e9e5d3d98a49 "$packet/build_certificate.py" \
  | sha256sum --strict --check > "$results/generator-source-check.log"
archive_input="$GITHUB_WORKSPACE/evidence/verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/certificates/c3333-catalog-review.tar.gz"
printf '%s  %s\n' aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612 "$archive_input" \
  | sha256sum --strict --check > "$results/catalog-archive-check.log"
run_bounded 90 python3 -I "$packet/build_certificate.py" --archive "$archive_input" \
  --output "$runtime/generated" --mode probes > "$results/generation-console.log" 2>&1
cp -- "$runtime/generated/CatalogInput35.lean" "$packet/derived/"
cp -- "$runtime/generated/GENERATION.json" "$results/generated-manifest.json"

# Recreate the bounded interval plan and probe statements from the actual CNF.
printf '%s  %s\n' 086acf1755ce94e2dcda643f30c2bc62b929d772bfb940e37a51e1e5ff68507b "$packet/generate_prefix_pilot.py" \
  | sha256sum --strict --check > "$results/prefix-generator-source-check.log"
printf '%s  %s\n' a0f08557b62d7d6b2c1b923134703928c62365683f13be92ab87895fcbd5a142 "$packet/reference/clause-witness-replay.py" \
  | sha256sum --strict --check > "$results/clause-mirror-source-check.log"
printf '%s  %s\n' 86ed09a995f4aa3f32485e074da8326288dcfa586c9188d59395d64d97547b97 "$packet/derived/CornerClauseWitnessReview.lean" \
  | sha256sum --strict --check > "$results/clause-candidate-source-check.log"
run_bounded 30 python3 -I "$packet/generate_prefix_pilot.py" --archive "$archive_input" \
  --mirror "$packet/reference/clause-witness-replay.py" \
  --candidate-source "$packet/derived/CornerClauseWitnessReview.lean" \
  --output "$runtime/generated-prefix" > "$results/prefix-generation-console.log" 2>&1
cmp -- "$runtime/generated-prefix/prefix-interval-plan.json" "$packet/prefix-interval-plan.json"
for module in CornerDerivedPrefixReview CornerDerivedPrefixCoverProbeReview CornerDerivedPrefixInteriorProbeReview CornerDerivedPrefixExteriorProbeReview; do
  cmp -- "$runtime/generated-prefix/$module.lean" "$packet/derived/$module.lean"
done
cp -- "$runtime/generated-prefix/GENERATION.json" "$results/prefix-generated-manifest.json"

run_bounded 60 python3 -I "$packet/run_hosted.py" prepare \
  --packet "$packet" --original "$GITHUB_WORKSPACE/original" \
  --formal "$GITHUB_WORKSPACE/formal" --canonical "$GITHUB_WORKSPACE/canonical" \
  --results "$results" > "$results/prepare.log" 2>&1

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
run_bounded 1200 lake exe cache get > "$results/cache.log" 2>&1
printf '%s  %s\n' c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9 lake-manifest.json \
  | sha256sum --strict --check > "$results/manifest-after-cache.log"
while read -r name expected; do
  actual=$(git -C ".lake/packages/$name" rev-parse HEAD)
  test "$actual" = "$expected"
  printf '%s\t%s\n' "$name" "$actual" >> "$results/dependency-heads.tsv"
done < <(jq -r '.packages[] | [.name,.rev] | @tsv' lake-manifest.json)
run_bounded 300 lake build OMAStatements.S_oeis_a214294 > "$results/statement-build.log" 2>&1
test -s .lake/build/lib/lean/OMAStatements/S_oeis_a214294.olean
sha256sum .lake/build/lib/lean/OMAStatements/S_oeis_a214294.olean > "$results/statement-olean.sha256"
cd "$GITHUB_WORKSPACE"

# Build an empty local container wrapper around the already installed host
# binaries. No image pull or network access is available to helper compilation.
rootfs="$runtime/container-rootfs"
mkdir -p "$rootfs"/{usr,etc,tmp,out,packet}
for name in bin sbin lib lib64; do ln -s "usr/$name" "$rootfs/$name"; done
tar -C "$rootfs" -cf "$runtime/rootfs.tar" .
run_bounded 30 docker import "$runtime/rootfs.tar" "$container:local" > "$results/container-image-id.txt"
helper_rc=0
run_bounded 1530 docker run --rm --name "$container" --network none --read-only \
  --cap-drop ALL --security-opt no-new-privileges --pids-limit 256 --cgroupns=private --memory 6g --cpus 2 \
  --user "$(id -u):$(id -g)" --tmpfs /tmp:rw,nosuid,nodev,size=512m,mode=1777 \
  -v /usr:/usr:ro -v /etc/ld.so.cache:/etc/ld.so.cache:ro \
  -v "$toolchain:$toolchain:ro" -v "$packet:/packet:ro" \
  -v "$GITHUB_WORKSPACE/formal:$GITHUB_WORKSPACE/formal:ro" -v "$results:/out:rw" \
  -e LANG=C.UTF-8 -e PATH="$toolchain/bin:/usr/bin:/bin" \
  -e GIT_NO_LAZY_FETCH=1 -e GIT_OPTIONAL_LOCKS=0 -e GIT_TERMINAL_PROMPT=0 \
  -w /out "$container:local" python3 -I /packet/run_hosted.py compile \
  --packet /packet --formal "$GITHUB_WORKSPACE/formal" --output /out --lean "$lean_bin" \
  > "$results/compile-console.log" 2>&1 || helper_rc=$?
printf '%s\n' "$helper_rc" > "$results/helper.exit"

run_bounded 60 python3 -I "$packet/run_hosted.py" postcheck \
  --packet "$packet" --canonical "$GITHUB_WORKSPACE/canonical" \
  --formal "$GITHUB_WORKSPACE/formal" --results "$results" \
  > "$results/postcheck.log" 2>&1
run_bounded 60 python3 -I "$packet/run_hosted.py" receipt \
  --packet "$packet" --results "$results" --exit-code "$helper_rc" \
  > "$results/receipt.stdout.log" 2> "$results/receipt.stderr.log"
test "$helper_rc" = 0
