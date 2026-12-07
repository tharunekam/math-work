#!/usr/bin/env bash
set -euo pipefail
mkdir -p result canonical/proofs canonical/reductions
test "$(git -C evidence rev-parse HEAD)" = "$W402_SOURCE"
test "$(git -C canonical rev-parse HEAD)" = "$W402_CHECKED_COMMIT"
test "$(git -C canonical rev-parse HEAD:tools/check.sh)" = "${W402_CHECKER_BLOB:-86418813a1ec40ac6f59c89920c7201c5788af1a}"
test "$(git -C canonical rev-parse HEAD:reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.lean)" = 7c55faf79af5b591424c4fc75a9463b59bb2ccfa
test "$(git -C formal rev-parse HEAD)" = "$FORMAL"
(cd packet/files && sha256sum --check ../sha256.txt)
cp -a packet/files/reductions/. canonical/reductions/
cp -a packet/files/proofs/. canonical/proofs/
git -C canonical diff --exit-code HEAD
printf '%s\n' "$CANONICAL" "$W402_CHECKED_COMMIT" "$FORMAL" "$MATHLIB" "$GITHUB_SHA" > result/revisions.txt
cp packet/sha256.txt result/source-sha256.txt
cp "packet/$LANE.txt" result/selection.txt
installer=evidence/research/lefttosolve/oeis-a271648/checker/elan-init.sh
printf '%s  %s\n' a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53 "$installer" | sha256sum --check
bash "$installer" -y --no-modify-path --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.33.1
(cd formal && lean --version) | tee result/lean-version.txt
grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 result/lean-version.txt
native_lean=$(cd formal && "$HOME/.elan/bin/elan" which lean)
side_rc=0
python3 -I "harness/research/math-fleet/workers/w402/checker/masked-seed-stock/sidecar.py" "$native_lean" || side_rc=$?
printf '%s\n' "$side_rc" > result/sparse-sidecar.exit
(cd formal && lake exe cache get) >result/cache.log 2>&1
test "$(git -C formal/.lake/packages/mathlib rev-parse HEAD)" = "$MATHLIB"
lean_bin=$(cd formal && "$HOME/.elan/bin/elan" which lean)
toolchain=$(dirname "$(dirname "$lean_bin")")
base="$RUNNER_TEMP/w402-rootfs"
out="$RUNNER_TEMP/w402-out"
mkdir -p "$base"/{usr,etc,tmp,repo,out} "$out"
for item in bin sbin lib lib64; do ln -s "usr/$item" "$base/$item"; done
tar -C "$base" -cf - . | docker import - w402-lts-rootfs:local >/dev/null
failures=0
while IFS= read -r file; do
  test -n "$file" || continue
  tag=$(basename "$file" .lean)
  rm -f "$out/verdict.json"
  printf '%s\n' "bash /repo/tools/check.sh $file /out/verdict.json" >"result/$tag-command.txt"
  rc=0
  began=$(date -u +%s)
  timeout -k 20 6800 docker run --rm --network none --read-only --cap-drop ALL \
    --security-opt no-new-privileges --pids-limit 512 --user "$(id -u):$(id -g)" \
    --tmpfs /tmp:rw,nosuid,nodev,size=2g,mode=1777 \
    -v /usr:/usr:ro -v /etc/ld.so.cache:/etc/ld.so.cache:ro \
    -v "$toolchain:$toolchain:ro" -v "$PWD/canonical:/repo:ro" \
    -v "$PWD/formal:$PWD/formal:rw" -v "$out:/out:rw" \
    -e LANG=C.UTF-8 -e PATH="$toolchain/bin:/usr/bin:/bin" -e OMA_FC="$PWD/formal" \
    -w /repo w402-lts-rootfs:local bash /repo/tools/check.sh "$file" /out/verdict.json \
    >"result/$tag-checker.log" 2>&1 || rc=$?
  ended=$(date -u +%s)
  printf '{"elapsed_seconds":%d,"started_unix":%d,"ended_unix":%d,"exit":%d}\n' "$((ended-began))" "$began" "$ended" "$rc" > "result/$tag-timing.json"
  cat "result/$tag-timing.json"
  cat "result/$tag-checker.log"
  printf '%s\n' "$rc" > "result/$tag-checker.exit"
  if test -f "$out/verdict.json"; then cp "$out/verdict.json" "result/$tag-verdict.json"; fi
  if [ -f "result/$tag-verdict.json" ]; then
    cat "result/$tag-verdict.json"
    python3 -I -c 'import base64,hashlib,json,sys; raw=open(sys.argv[1],"rb").read(); print("W402_MASKED_SEED_STOCK "+json.dumps({"sha256":hashlib.sha256(raw).hexdigest(),"base64":base64.b64encode(raw).decode()}))' "result/$tag-verdict.json"
  fi
  if test "$rc" != 0; then
    diag="$PWD/formal/W402MaskedSeedDiagnostic.lean"
    cp "$PWD/canonical/$file" "$diag"
    printf '\n#print axioms OMA.solution\n' >> "$diag"
    rawrc=0
    (cd formal && timeout -k 20 900 lake env lean -j1 W402MaskedSeedDiagnostic.lean) >"result/$tag-diagnostic.stdout" 2>"result/$tag-diagnostic.stderr" || rawrc=$?
    printf '%d\n' "$rawrc" >"result/$tag-diagnostic.exit"
    head -c 16000 "result/$tag-diagnostic.stdout" || true
    head -c 16000 "result/$tag-diagnostic.stderr" || true
  fi
  if test "$rc" != 0 || ! jq -e --arg file "$file" '.file == $file and .verdict == "accepted"' "result/$tag-verdict.json"; then
    failures=$((failures+1))
  fi
done < "packet/$LANE.txt"
test "$failures" = 0
