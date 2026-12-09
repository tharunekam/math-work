#!/usr/bin/env bash
set -euo pipefail
mode="$1"
repo="$GITHUB_WORKSPACE/code"
source="$GITHUB_WORKSPACE/ledger-work/evidence"
dest='research/math-fleet/workers/w47/publication/verified-public-receipts'
branch="verification/w47-public-receipts-${GITHUB_RUN_ID}-a${GITHUB_RUN_ATTEMPT}"
if ! git -C "$repo" show-ref --verify --quiet "refs/heads/$branch"; then
  git -C "$repo" switch -c "$branch"
else
  git -C "$repo" switch "$branch"
fi
mkdir -p "$repo/$dest"
cp -R "$source/." "$repo/$dest/"
git -C "$repo" add --sparse -- "$dest"
if ! git -C "$repo" diff --cached --quiet; then
  git -C "$repo" -c user.name='Formal verification runner' -c user.email='verification@users.noreply.github.com' commit -m "$mode"
fi
git -C "$repo" push origin "HEAD:refs/heads/$branch"
printf 'DURABLE_RESEARCH_RECEIPTS %s %s %s\n' "$branch" "$(git -C "$repo" rev-parse HEAD)" "$dest"
