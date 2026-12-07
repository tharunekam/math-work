#!/usr/bin/env bash
# Verify exactly one H4 candidate in a new project using the pinned public dependencies.
set -euo pipefail
export GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
umask 022
workspace=$(mktemp -d /workspaces/erdos28-h4.XXXXXX)
printf 'H4 verification directory %s\n' "$workspace"
exec > >(tee "$workspace/session.log") 2>&1
old=/workspaces/erdos13-check.KAY2F9/formal-clean
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
base=${1:-14aa6c8578db4df935597e2ab40ffd789c559cdc}
source_commit=${2:-71a6d76d889ca32c1c8a90179a9e4da7f61a1725}
blob=${3:-b3a3ab98171c255c4c19da470fdf949e7b43258a}
target=Erdos28.erdos_28.R1.H1.R3.H1.R1.H4
proof=proofs/$target.lean
asset=research/math-fleet/workers/w9061583/five-coordinate/candidate/$proof
[[ $base =~ ^[0-9a-f]{40}$ && $source_commit =~ ^[0-9a-f]{40}$ && $blob =~ ^[0-9a-f]{40}$ ]]
formal=$workspace/formal
checker=$workspace/checker
receipt=$workspace/receipt
mkdir -p "$receipt"
test "$(git -C "$old" rev-parse HEAD)" = "$pin"
git clone -q --no-hardlinks --no-checkout "$old" "$formal"
git -C "$formal" checkout -q --detach "$pin"
mkdir -p "$formal/.lake"
cp -a --reflink=auto "$old/.lake/build" "$formal/.lake/build"
packages=$(realpath "$old/.lake/packages")
lower=$formal/.lake/packages
mkdir -p "$lower" "$workspace/pkg-upper" "$workspace/pkg-work"
if sudo -n mount -t overlay overlay -o "lowerdir=$packages,upperdir=$workspace/pkg-upper,workdir=$workspace/pkg-work" "$lower"; then
  echo 'Dependency cache is mounted with a private copy-on-write layer.'
elif sudo -n mount --bind "$packages" "$lower"; then
  sudo -n mount -o remount,bind,ro "$lower"
  findmnt -n -o OPTIONS -T "$lower" | tr ',' '\n' | grep -qx ro
  echo 'Dependency cache is mounted read-only.'
else
  cd "$workspace"
  if command -v fuse-overlayfs >/dev/null; then
    overlay_bin=$(command -v fuse-overlayfs)
  else
    apt-get download fuse-overlayfs
    mkdir -p "$workspace/overlay-tool"
    dpkg-deb -x "$workspace"/fuse-overlayfs_*.deb "$workspace/overlay-tool"
    overlay_bin=$workspace/overlay-tool/usr/bin/fuse-overlayfs
  fi
  "$overlay_bin" -o "lowerdir=$packages,upperdir=$workspace/pkg-upper,workdir=$workspace/pkg-work" "$lower"
  echo 'Dependency cache is mounted with a private FUSE copy-on-write layer.'
fi
findmnt -T "$lower" -n -o FSTYPE,OPTIONS | cut -c1-190
git init -q "$checker"
git -C "$checker" remote add origin https://github.com/lefttosolve2/open-math-agents.git
git -C "$checker" fetch -q --no-tags --depth=1 --filter=blob:none origin "$base"
git -C "$checker" sparse-checkout init --no-cone
printf '%s\n' '/tools/' '/data/' '/reductions/Erdos28.erdos_28.R1.lean' '/reductions/Erdos28.erdos_28.R1.H1.R3.lean' '/reductions/Erdos28.erdos_28.R1.H1.R3.H1.R1.lean' | git -C "$checker" sparse-checkout set --no-cone --stdin
git -C "$checker" checkout -q --detach FETCH_HEAD
test "$(git -C "$checker" rev-parse HEAD)" = "$base"
test -z "$(git -C "$checker" ls-tree HEAD -- "$proof")"
mkdir -p "$checker/proofs" "$checker/statements"
curl --fail --silent --show-error --location --retry 3 "https://raw.githubusercontent.com/tharunekam/math-work/$source_commit/$asset" -o "$checker/$proof"
test "$(git hash-object "$checker/$proof")" = "$blob"
git -C "$checker" add --sparse -- "$proof"
test "$(git -C "$checker" diff --cached --name-only)" = "$proof"
git -C "$checker" -c user.name='Proof verification' -c user.email='noreply@localhost' commit -qm "Verify the exact finite Erdos 28 H4 proof"
test -z "$(git -C "$checker" status --porcelain)"
cd "$checker"
git rev-parse HEAD > "$receipt/submission-head.txt"
git diff --name-only "$base" HEAD > "$receipt/submission-files.txt"
printf '%s\n' "$base" > "$receipt/checker-head.txt"
git -C "$formal" rev-parse HEAD > "$receipt/formal-head.txt"
sha256sum "$proof" tools/check.sh tools/lint.py data/catalog.json > "$receipt/sha256.txt"
(cd "$formal" && lean --version) | tee "$receipt/lean-version.txt"
python3 -I tools/lint.py "$proof" data/catalog.json | tee "$receipt/lint.json"
test "$(jq -r .meta.upstreamCommit data/catalog.json)" = "$pin"
printf 'env -i HOME=<home> PATH=<elan-and-system> CI=true OMA_FC=%s OMA_CHECK_GIT_SOURCE=1 bash tools/check.sh %s %s/verdict.json\n' "$formal" "$proof" "$receipt" > "$receipt/command.txt"
echo 'Starting the unmodified upstream checker.'
set +e
env -i HOME="$HOME" PATH="$PATH" CI=true OMA_FC="$formal" OMA_CHECK_GIT_SOURCE=1 bash tools/check.sh "$proof" "$receipt/verdict.json" > "$receipt/stdout.log" 2>&1
rc=$?
set -e
printf '%s\n' "$rc" > "$receipt/exit-status.txt"
cat "$receipt/stdout.log"
if test -s "$receipt/verdict.json"; then cat "$receipt/verdict.json"; fi
date -u +%FT%TZ > "$receipt/completed-utc.txt"
exit "$rc"
