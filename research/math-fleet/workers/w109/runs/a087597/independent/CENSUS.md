# Independent census through input index 4,000,000,000

A second C++ implementation enumerated every nonnegative triangular index through 4,000,000,000 inclusive. The output consists of the same 123 tuples as the four files in `../positive/`, including zero. It uses five-digit decimal chunks, a last-four-output-digit residue test with period 200,000 in the input index, and a final square-residue filter modulo 30,030. For each survivor it tests the integer square criterion exactly. The largest intermediate products fit in unsigned 64-bit arithmetic on this domain.

Compile `enumerate4b.cc` with `g++ -std=c++17 -O3` and run the resulting executable with a lower bound and an exclusive upper bound. Use `0 4000000001` for the complete range. Each emitted row gives the input index, triangular input, output index and triangular output. The independent Python auditor checks the transform using decimal strings and arbitrary-precision arithmetic.

## Comparison with earlier work

Robert Israel's August 2024 b-file lists terms 1–100. On November 29, 2026, @yantisj2 published explicit input and output indices and a Lean membership verification for terms 101–116. W07's earlier branch lists the values of terms 101–120. Their earlier work deserves credit for these memberships. This census reproduces those values and verifies three subsequent witnesses at indices 2,142,401,532, 3,793,144,181 and 3,944,052,900. A literal search across 535 distinct files in research paths containing `087597` over the 103 fetched branch snapshots found the three input values only in W109. That search and public exact-value searches have limited coverage and do not establish worldwide priority.

- [OEIS entry and Robert Israel's table](https://oeis.org/A087597)
- [Original archived public note and Lean argument by @yantisj2](https://github.com/tharunekam/math-work/blob/c816cb4779cee1e3c8118c0a0344f982e83b4f64/research/math-fleet/workers/w07/runs/20261203T0739Z-a087597-594793f51e18/source/agent-brief-20261203T0741Z.txt#L74-L107)
- [W07's earlier extra-seed list](https://github.com/tharunekam/math-work/blob/783255999afc09868a0e687579502875fe27ae01/research/math-fleet/workers/w07/runs/20261203T0739Z-a087597-594793f51e18/scout/extra-seeds.txt)

## Canonical reduction R1.H2

The two repeated input blocks must have the same width. In a most-significant-digit-first word, each inserted block follows an anchor and ends with that same digit. Going from the first input word to the second inserts one copy after each of two distinct anchor positions. Consequently the input width increases by twice the block width. The condition that the most significant digit is nonzero prevents padding from changing this count. The prescribed input and output index increments are both positive.

Among the 123 ordinary witnesses, 3,279 ordered pairs pass the input-width and positive-increment tests. For each surviving pair, let q be 10 raised to the block width. The next prescribed indices are n₂ = n₁ + q(n₁−n₀) and j₂ = j₁ + q(j₁−j₀). None of the 3,279 satisfies D(T(n₂)) = T(j₂).

Direct enumeration of both anchor positions gives only one word-compatible pair and only one decomposition. The inputs are 21 and 2211, with indices 6 and 66. Their images are 1 and 10, with indices 1 and 4. Repeating each inserted block again gives 222111, which is exactly T(666). Its image is 100 and the required T(34) is 595. The calculation checks the reduction's word orientation independently. W07's earlier global exclusions already cover the widths in this census. The finite pair count supplies a check of that earlier work.

Removing the power-of-ten ratio requirement leaves just four positive-slope rational lines containing at least three observed index pairs. None contains an input index larger than 94. The output of `pair_audit.py` records the lines, all points on them, counts by width and the unique word pair.

- [Canonical reduction](https://github.com/lefttosolve2/open-math-agents/blob/87d8e5f8d9cbee37fdfaa05ef3cf7e28c7f6cebd/reductions/oeis-a087597.R1.lean)
