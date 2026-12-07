#!/usr/bin/env bash
# Verify the committed worker source and clean candidate from a dedicated Linux workspace.
set -euo pipefail
worker=$(git rev-parse --show-toplevel)
cd "$worker"
for program in gh git jq python3 curl; do command -v "$program" > /dev/null; done
if ! command -v zstd > /dev/null; then
  sudo apt-get update -qq
  sudo apt-get install -y zstd
fi
git rev-parse HEAD
test "$(git hash-object research/math-fleet/workers/w9061567/Target.lean)" = 0874bb2ebc7f4506711fad1218140bb40dc46aa6
mkdir -p verification-result "$HOME/.cache/w9061567-verification"
result="$worker/verification-result"
export TMPDIR="$HOME/.cache/w9061567-verification"
cp research/math-fleet/workers/w9061567/publication/clean-candidate.json "$result/candidate.json"
git rev-parse HEAD > "$result/driver-checkout.txt"
repo=tharunekam/open-math-agents
base=2e33ceb807891c1839488d793929c3b7e8d9f5a2
head=c966d876ba6a6f7fa7f27f9c7b223596cfc5694d
blob=0874bb2ebc7f4506711fad1218140bb40dc46aa6
gh api "repos/$repo/compare/$base...$head" > "$result/clean-diff.json"
gh api "repos/$repo/git/blobs/$blob" --jq .content | base64 -d > "$result/submission.lean"
cmp "$result/submission.lean" research/math-fleet/workers/w9061567/Target.lean
date -u +%FT%TZ > "$result/started-at.txt"
bash research/math-fleet/workers/w9061567/verification/wsl-clean.sh "$worker"
date -u +%FT%TZ > "$result/finished-at.txt"
