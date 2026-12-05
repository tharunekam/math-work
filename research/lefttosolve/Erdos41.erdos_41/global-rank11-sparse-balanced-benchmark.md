# Checked sparse and balanced bit-scan comparison

Both versions prove the same 27-lemma rank-eleven branch fragment from `GlobalRank11Cut3_11Stage0.lean` at `2ce0fbdcfe73a2502f1400a7c46f11ad4312b8f0`. The balanced version is the source unchanged. The sparse version imports `FrontierHighestBits` and replaces every standalone `decide +kernel` with `exact FrontierHighestBits.run _ _ _ _ _ (by decide +kernel)`. The two output names differ to keep the test objects independent.

The sparse run completed first in 37.640 wall seconds. The subsequent balanced run completed in 14.385 seconds. These measurements share a loaded executor, and the later job can benefit from cached input files. There is no demonstrated time advantage from removing the highest set bit on this checked fragment. The large replay continues using the balanced checker. The sparse soundness theorem and its separate aggregate call-count profile remain available.

```bash
cd /workspace/scratch/2f9ad24c3535/formal-checkpoints/canonical-19/highest
export LEAN_PATH="$PWD:$PWD/../global:$PWD/../minimax-review:$PWD/../exact-guard/split:$PWD/../exact-guard:$PWD/..:$PWD/../..:$PWD/../../../verify-w48"
b=/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean
"$b" -M650 -j1 -o /dev/shm/SparseBench.olean SparseBench.lean
"$b" -M650 -j1 -o /dev/shm/BalancedBench.olean BalancedBench.lean
```

Both used release 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The process peak RSS counter was cumulative over the two children.

```text
f2e8d29d82c09833a83c61a8982b5e59670ca653f035b735a6e41493aae19a97  BalancedBench.lean
041b33d0dfdb08dd8b8c4ff33f8d1f6aca8c2713f56a6cbdfd724118f3a693f0  SparseBench.lean
SparseBench exit=0 seconds=37.640 cumulative_peak_rss_kib=315764
'Erdos41.GlobalRank11Certificate.part_0_3_11_13_42' depends on axioms: [propext, Quot.sound]
BalancedBench exit=0 seconds=14.385 cumulative_peak_rss_kib=323440
'Erdos41.GlobalRank11Certificate.part_0_3_11_13_42' depends on axioms: [propext]
```
