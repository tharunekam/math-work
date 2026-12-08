# Four-term-progression-free boards on 90 sites

The four Lean modules verify 1,154 distinct 40-point subsets of the integers from 0 through 89. Every listed subset avoids four-term arithmetic progressions of positive common difference. The lists use the orientation with more selected sites in the first 45 positions.

| Left sites | Right sites | Verified words | Lean theorem |
| ---: | ---: | ---: | --- |
| 21 | 19 | 890 | `physical21` |
| 22 | 18 | 247 | `physical22` |
| 23 | 17 | 17 | `physical23` |

The corresponding `inventory21`, `inventory22`, and `inventory23` theorems check the lengths and distinctness of the three lists. The differing left populations make the lists disjoint. Catalogue exhaustiveness and the upper bound of 40 for all 90-site boards require separate proofs.

W382 recorded the original boards at `3021e378cac007878a45208550340837f48b77c9`. The repair at `ac9d97e028a3adf36db4f6e07fd5bc8415ed5978` preserves the words, uses the Lean 4.33.1 Boolean conjunction lemma, and proves distinctness by checking strict increase in blocks. The independent replay completed all four modules and eight axiom audits. Its two reported axioms are `propext` and `Quot.sound`. [Original catalogue](https://github.com/tharunekam/math-work/tree/3021e378cac007878a45208550340837f48b77c9/research/math-fleet/workers/w382/native/forty-attainers) · [Stock checker receipt](stock-replay/corrected-kernel.json) · [Replay provenance](stock-replay/origin.json)

## Reproduce the replay

With Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Python 3 on the path, run these commands from the repository root. The checker writes module outputs and a fresh receipt into a temporary directory.

```sh
root=$(pwd)
revision=$(git rev-parse HEAD)
out=$(mktemp -d)
(
  cd "$out" || exit 1
  CANDIDATE="$revision" GITHUB_SHA="$revision" GITHUB_RUN_ID=local \
    python3 "$root/verification/erdos142-forty-witnesses/check.py"
)
```
