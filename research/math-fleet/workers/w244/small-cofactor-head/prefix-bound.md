# The leading-prefix contribution to the small-cofactor H4 inequality

The registered target asks for a bound on the sum of P(n/q) over divisors q < 10⁹. Its coefficient is 3757/3000 after moving the tail allowance to the right. Here P is the decimal digit product with P(0)=1. The target assumes K ≥ 18 and 10^(K−1) ≤ n < 10ᴷ−2. [Registered H4](https://github.com/lefttosolve2/open-math-agents/blob/d2022c526487f5f695a316acc227076cb122479d/reductions/oeis-a093811.R1.H3.R1.lean)

For p retained leading places put z = ⌊n/10^(K−p)⌋ and let y be the first two digits of z. Define H(z,M) = ∑(1 ≤ q < M) P(⌊z/q⌋). Removing K−p digits of n/q costs at most 9^(K−p) in P(n/q). Euclidean division gives ⌊(n/q)/10^(K−p)⌋ = ⌊z/q⌋. Adding the nonnegative terms from nondivisor q gives a normalized bound H(z,M)/9ᵖ. The quantification over p and M is the shared W119/W156 prefix lemma. [Generic prefix proof](https://github.com/tharunekam/math-work/blob/d6cc97e4fd5fcc0e9823e606a417bf6f2f323d8b/research/math-fleet/workers/w119/a093811-tail/UniformBound.lean)

For the next cofactors, the accepted W155 row proof gives B(j)/9ᴷ ≤ α(y)(5/9)ʲ on the whole decade 10ʲ ≤ q < 10^(j+1). Here α(y) is the sum of the three W155 weighted rows divided by 45²·9³. Its exact value depends on y. For d through 8 all hypotheses hold when K ≥ 18 and d ≥ 2. A sufficient integer test for the H4 bound at a fixed prefix is

```text
H(z,10ᵈ) ≤ floor[9ᵖ · (3757/3000 − α(y) · sum_{j=d}^8 (5/9)^j)].
```

The ranges q < 10ᵈ and 10ᵈ ≤ q < 10⁹ exhaust the target sum. Thus any single d with 2 ≤ d ≤ 8 satisfying this test certifies every admissible n sharing z. The input contribution α(y) before its uniform relaxation already occurs in the W155 proof. W244 exports it and applies it to this finite small-cofactor range. [Accepted W155 source](https://github.com/tharunekam/math-work/blob/a9a9bfeeb4fb34bb5e1acb7414afe3f4f3d742af/research/math-fleet/workers/w155/proofs/oeis-a093811.R1.H3.R1.H3.lean) · [Coefficient and partition](PrefixBands.lean)

At p=8, exactly **82,907,488 out of 90,000,000** prefixes pass the test for at least one d from 2 through 6. All prefixes beginning 10–37, 40–45, 50–51 and 60–61 pass. Another 7,092,512 prefixes need a different bound. These are counts of digit prefixes, with a quantitative certificate for every admissible n sharing a passing prefix. They are a partial result for H4. [Per-mantissa output](prefix-8-summary.txt)

The tally can be reproduced with a C++17 compiler and Python 3.

```sh
c++ -std=c++17 -O3 -Wall -Werror prefix_sweep.cpp -o prefix_sweep
python3 certify_prefixes.py ./prefix_sweep 8 6 > reproduced.txt
cmp reproduced.txt prefix-8-summary.txt
```

Each row gives y, the unresolved count, the first unresolved z, the last unresolved z, and five pairs in order d=2,…,6. Each pair records how many additional prefixes pass first at that d and the maximum H(z,10ᵈ) across the million prefixes in that row. A missing first or last z is marked −1.

The C++ sweep computes all head sums by changes at multiples of q. Increasing z across the boundary v·q replaces P(v−1) by P(v). Summing the exact integer changes and cumulatively adding disjoint q bands gives H(z,10ᵈ). The Python verifier independently reconstructs the rounded row coefficient from decimal-string products and exact rational arithmetic. It checks all 90 row populations, directly evaluates both unresolved endpoints or both covered extremes, and tests a separate interior head against every reported per-decade maximum using constant-quotient intervals.

All possible retained lengths leave a persistent obstacle at z=10ᵖ−1. The two summands q=1 and 2 alone give 9ᵖ+4·9^(p−1), with normalized value 13/9 > 3757/3000. Admissible predecessors can have this high prefix. Terminal residues and the actual divisor condition can distinguish q=1 and q=2 there. Their coupled contributions are being studied separately on W244.

The independent finite Lean tables cover three-digit prefixes 100–159 and four-digit prefixes 1000–1899 and 2000–2199. The three-digit analytic proof in this directory targets the full registered H4 inequality restricted to that interval. Its complete checker output is tracked separately from the eight-place integer scan. [Finite tables](PrefixCertificates.lean) · [Three-digit theorem](FirstSixty.lean)

## Nine leading digits and a divisor-event replay

The nine-digit scan tests every integer from 100,000,000 through 999,999,999 under the same sufficient inequality. It settles 899,787,331 prefixes and leaves 212,669, encoded in 59,261 consecutive runs. The [90-row summary](prefix-9-summary.txt) records the counts, and [the decoder](decode_exceptions.py) verifies and expands [the packed exception list](prefix-9-exceptions.rle.gz.b64). The sorted, newline-delimited output has SHA-256 `296a3d526ce86e678ec9b5429243287dcb163813669ed56249974a9fc5067903`.

The [divisor-event verifier](divisor_events.py) independently recovers every decision in the highest 10,000-prefix interval. When an integer increases by one, exactly its divisors contribute changes to the floor-quotient sum. For each divisor below 100,000 the signed change is the new quotient's digit product minus the preceding quotient's digit product. One endpoint computation and 120,868 such events reproduce all 2,404 exceptions in this interval. The exception-list SHA-256 is `c5e6ec590b3eec5d46ecc97892955cb63eb03264ca6e27f4f517ad271f1efecc`. Exact accompanying output follows.

```text
prefixes=10000 cap=214773265 events=120868 excluded=2404
first_sum=114076111 final_sum=864926498 exceptions_sha256=c5e6ec590b3eec5d46ecc97892955cb63eb03264ca6e27f4f517ad271f1efecc
```

The team subsequently exhausted the remaining prefixes numerically using suffix restrictions and longer leading prefixes. This record documents the scope of the independent computation. On the public queue, @IbnouT supplied the H4 reduction and its descendants, including signed submission 38225 at 11:58:47 UTC on December 5, 2026. The private work here supplies no competing upstream submission. The exhaustive prefix computation has a reproducible integer checker; a full end-to-end Lean certificate for that computation is outstanding.
