# Kernel reconstruction of the sharp H2 span bound

The generated theorem says that a packet coloring on 16 ordered points with the seven fixed H2 signs must contain an increasing true five-chain, an increasing false six-chain, a joined (4, 4) pair of endpoint span at most 11, or a joined (5, 3) pair of endpoint span at most 12. The first two possibilities are excluded by the registered monochromaticity hypotheses. This is a supplementary refinement of the accepted H2 submission.

The verified LRAT input has SHA-256 `0187a1a8cd376e83788b55a12fa6053d6f64bea35ea440b33972e2361d16616b`. The generator independently replays all 11,143 learned clauses and 341,342 propagation hints. The resulting Lean source verifies all 9,593 used geometric clauses. Each of the 34 module sources has a recorded SHA-256 in `modules.json`. The geometric rules and certificate occupy separate modules so that the kernel can check individual ranges in fresh processes.

From the worker directory with Lean 4.33.1 installed through elan, generate and check the sources in a fresh output directory.

```sh
python3 sharpness/bounded/generate.py . sharpness/BoundedRules.lean sharpness/separate-spans.lrat.gz --output bounded-build
python3 sharpness/bounded/compile.py bounded-build base bounded-log/base
for shard in $(seq 0 11); do
  python3 sharpness/bounded/compile.py bounded-build "$shard" "bounded-log/$shard" || exit 1
done
python3 sharpness/bounded/compile.py bounded-build final bounded-log/final
```

A successful final kernel run audits `W241Bounds.bounded_outcome_for_H2`. The independent C upper-bound receipt and two explicit lower-bound colorings are in `../separate-spans.json`. Compiler results are recorded when the corresponding modules have actually passed.
