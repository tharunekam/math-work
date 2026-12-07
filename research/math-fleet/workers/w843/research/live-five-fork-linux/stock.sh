#!/usr/bin/env bash
set -euo pipefail
# The official checker uses a writable formal checkout for its compiled imports.
# Each run has an isolated network, a read-only submission tree, and its own verdict.
canonical="$PWD/canonical"
formal="$PWD/formal"
here="$PWD/result"
lean_bin=$(cd formal && "$HOME/.elan/bin/elan" which lean)
toolchain=$(dirname "$(dirname "$lean_bin")")
rootfs="$RUNNER_TEMP/w843-fork-rootfs"
mkdir -p "$rootfs"/{usr,etc,tmp,repo,out}
for link in bin sbin lib lib64; do ln -s "usr/$link" "$rootfs/$link"; done
tar -C "$rootfs" -cf - . | docker import - w843-fork-rootfs:local >/dev/null
test "$(git -C "$canonical" rev-parse HEAD)" = ff993226cdfcdc5ee5390c16a973e897a2eb673d
test "$(git -C "$canonical" rev-parse HEAD:tools/check.sh)" = e3cc4141ebb9e7fa868aff1ba8fd2e33f6c2a26e
test "$(git -C "$canonical" rev-parse HEAD:tools/lint.py)" = 1de1860775096b64aa201a05483e73a5b8309d61
failed=0
for member in Reduction H1 H4 H2 H3; do
  out="$RUNNER_TEMP/w843-fork-verdict-$member"
  mkdir -p "$out"
  rel=$(jq -er --arg n "$member" '.files[$n].path' "$here/clean-tree.json")
  expected=$(jq -er --arg n "$member" '.files[$n].sha256' "$here/clean-tree.json")
  printf '%s  %s\n' "$expected" "$canonical/$rel" | sha256sum --check
  container="w843-fork-$GITHUB_RUN_ID-$GITHUB_RUN_ATTEMPT-$member"
  args=(docker run --name "$container" --network none --read-only --cap-drop ALL
    --security-opt no-new-privileges --pids-limit 512 --user "$(id -u):$(id -g)"
    --tmpfs /tmp:rw,nosuid,nodev,size=2g,mode=1777
    -v /usr:/usr:ro -v /etc/ld.so.cache:/etc/ld.so.cache:ro -v "$toolchain:$toolchain:ro"
    -v "$canonical:/repo:ro" -v "$formal:$formal:rw" -v "$out:/out:rw"
    -e LANG=C.UTF-8 -e PATH="$toolchain/bin:/usr/bin:/bin" -e OMA_FC="$formal"
    -w /repo w843-fork-rootfs:local bash /repo/tools/check.sh "$rel" /out/verdict.json)
  printf '%q ' "${args[@]}" > "$here/$member-command.txt"
  rc=0
  timeout -k 20 3250 "${args[@]}" > "$here/$member-checker.log" 2>&1 || rc=$?
  printf '%d\n' "$rc" > "$here/$member.exit"
  docker inspect --format '{{json .State}}' "$container" > "$here/$member-container.json"
  docker rm -f "$container" >/dev/null
  cat "$here/$member-checker.log"
  if test -s "$out/verdict.json"; then
    cp "$out/verdict.json" "$here/$member-verdict.json"
    cat "$out/verdict.json"
  fi
  if test "$rc" -ne 0 || ! jq -e --arg p "$rel" '.ok and .verdict=="accepted" and .file==$p' "$out/verdict.json"; then
    failed=1
    if test "$member" = Reduction; then break; fi
  fi
done
git -C "$canonical" diff --exit-code HEAD
exit "$failed"
