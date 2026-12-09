# Pair-sum decoding for a dense Sidon construction

For mixed-radix words with valid digits and positive heights, the theorem `DenseSidon.MixedRadix.BinaryHeight.pair_iff` characterizes equality of two pair sums. Order the two heights within each pair from larger to smaller. The sums agree exactly when the two larger heights agree, the two smaller heights agree, and the two payloads have the same sum in every digit position.

The largest height follows from the range containing the pair sum. Removing its marker exposes the smaller height. Division at each digit then separates its marker and payload. The capacity theorem bounds the total radix product at positive height $k$ by $2^k(2k)$ times the unmarked product. These are encoding results for the dense Sidon construction in Erdős 39.

The independent theorem `E39WeightedDeletion.geometric` controls the number of discarded labels when the deletion exponent grows by at least one bit per active height. If the charge at height $j$ is at most $C2^{b_j}$ and is zero before the first active height, then
\[
\sum_{j=0}^K \operatorname{charge}(j)+C\le C2^{b_K+1}.
\]
The companion length identity applies this estimate to the actual concatenation of finite deletion lists.

The original Windows kernel accepted all eleven encoding modules and nineteen axiom audits. The Linux kernel accepted both deletion theorems with warnings treated as errors. The original archive, source hashes, commands and diagnostics accompany the source. The one-half density exponent required by Erdős 39 remains open.

## Reproduce the proofs

From this directory, run the following with Python 3.9 or later and the official Linux Lean 4.33.1 executable.

```sh
python replay.py /path/to/lean-4.33.1-linux/bin/lean evidence
```

The script verifies the original archive and each of its members, compiles the twelve modules from source in dependency order, and compares all 21 axiom reports with the original receipts. The output directory contains every command, compiler stream and exit code.

[Original eleven-module kernel run](https://github.com/tharunekam/math-work/actions/runs/48163042582) · [Weighted deletion source and Linux receipts](https://github.com/tharunekam/math-work/commit/1e880938fddb7db965510f0eeff1574980998f33) · [Erdős 39 research record](https://github.com/tharunekam/math-work/pull/589)

## The 96-bit deletion bound

At heights whose deletion exponent grows by at least $g$ bits, `E39GapDeletion.geometric_gap` proves $(2^g-1)S_K+C \le C2^{b(K)+g}$ for the actual finite sum of charges. Here $C$ is the per-height coefficient and charges vanish below the first active height. For the ninety-six-bit schedule the multiplicative loss relative to the terminal allowance is at most $2^{96}/(2^{96}-1)$.

`E39RowGap.total_at_gap96` applies the inequality to the actual length of the concatenated lists of deletion records. `total_with_linear_factor` permits a separate bound $c(k+1)2^{b(k)}$ at each height and uses the terminal coefficient $c(K+1)$ just once in the result. The two new source files and their three declaration checks extend the replay to fourteen modules and twenty-four axiom reports.
