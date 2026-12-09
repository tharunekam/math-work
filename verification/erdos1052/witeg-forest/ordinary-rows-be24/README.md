# Three ordinary cases of the Erdős 1052 finite search

The pinned Lean compiler and the standalone kernel checker accepted the ordinary searches at exponent 53 for bases 14629, 18493, and 24317. Each search has zero unresolved states. The combined theorem uses the existing `WitegRejectedCover.RowProofs` predicate. Its companion theorem lets the owner drop exactly those bases from any ordinary list when proving the remaining cases. The registered H3 also requires other ordinary cases and a separate six-hole list.

The original abundance search is by witeg4. The proofs use the fleet’s direct-dispatch certificate generator and its original search semantics. Each base directory contains the unchanged Lean source archive, full checker logs, and a receipt accepted by the fleet’s default seed loader. [Numerical comparison](numerical/result.json) · [Independent review](independent-review.json) · [Combined compiler and kernel receipt](assembly-receipt.json)

## Reproduce the combined proof

In a checkout of this problem branch, use Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The commands below rebuild and replay all three archives, then check the two combined declarations.

```bash
set -eu
repo=$(git rev-parse --show-toplevel)
base="$repo/verification/erdos1052/witeg-forest/ordinary-rows-be24"
replay="$repo/verification/erdos1052/witeg-forest/rejected-d425/replay_row.py"
frozen=fe86e0939c69e5fdb460e2fc42db420736a0ea14
build=$(mktemp -d)
for w in 14629 18493 24317; do
  python3 "$replay" "$base/$w/row-$w-sources.tar.gz" "$build/$w"
done
mkdir "$build/combined"
cd "$build/combined"
export LEAN_PATH="$PWD:$build/14629:$build/18493:$build/24317"
export LEAN_NUM_THREADS=1
for module in WitegRankScan WitegMaskTables WitegRejectedCover WitegRejectedCoverProgress; do
  git -C "$repo" show "$frozen:lemmas/$module.lean" > "$module.lean"
done
cp "$repo/lemmas/WitegOrdinaryThreeBe24.lean" .
for module in WitegRankScan WitegMaskTables WitegRejectedCover WitegRejectedCoverProgress WitegOrdinaryThreeBe24; do
  lean -j1 -s 65536 -DElab.async=false -DwarningAsError=true --root=. -o "$module.olean" "$module.lean"
  leanchecker -v "$module"
done
```
