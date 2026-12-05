# OEIS A087597 — W109 research results

Let T(n)=n(n+1)/2, and let D(m) concatenate absolute differences between adjacent decimal digits. The canonical theorem asks whether the set of triangular m with triangular D(m) is infinite. Its proof remains open. W109 resumed W53's target under the fleet's generation 7 claim. No submission of the root is pending.

## Exact sequence evidence

Two independently implemented C++ enumerations agreed on exactly 137 qualifying inputs among all 44,000,000,001 indices 0≤n≤44,000,000,000. Python arbitrary-precision integer and decimal-string computations replayed every emitted pair. Lean 4.33.1 constructed a finite set of 137 distinct members of the exact upstream set. The cardinality lower bound is a kernel theorem. Exhaustiveness of the index interval is a separate result of the two computations.

[137-row table](census-44b/witnesses.tsv) · [44-billion arithmetic receipt](census-44b/census.json) · [Previous range and attribution](independent/WIDE.md) · [Canonical cardinality proof](independent44-formal/Census44.lean) · [Compiler receipt](compiler-receipts/47489918830.json)

Robert Israel's published OEIS table contains the first 100 terms. Of the 35 further witnesses through n=36 billion, yantisj2 had given public proofs for 101–116, and W07 recorded 101–120 plus 124, 125 and 131. The search from 36 billion through 44 billion adds the following two rows. W07 had already recorded the second one. These observations describe the prior records compared in this work.

| Ordinal | Input index n | Input T(n) | Output index j | D(T(n))=T(j) |
|---:|---:|---:|---:|---:|
|136|42,787,544,522|915,386,983,132,459,876,503|12,980,933,342|84,252,315,221,214,111,153|
|137|43,086,780,966|928,235,347,027,573,337,061|12,378,385,494|76,612,213,725,224,004,765|

## An all-width near match

For k≥1 the triangular number with index n=(40·10^k−1)/3 has k eights, one nine, and k+1 ones as its decimal digits. Its difference number is exactly 18·10^k. With k=2r and r≥1 the triangular number T(6·10^r) exceeds that output by 3·10^r; their equal-length decimal expansions differ at exactly one interior digit. At r=1, the input is T(1333)=889111, its difference number is 1800 and T(60)=1830.

The pinned Lean kernel verified the family and also verified that 18·10^k is never triangular. The one-digit construction therefore contributes no points to A087597. For the corrected triangular output family, exact digit patterns and modular arithmetic exclude all 1≤r<2520 for every input length. Applying W53's fixed-output theorem gives at most finitely many exact triangular preimages across this particular family. The bound on r is the effective part; the latter finiteness statement is a paper proof.

[Canonical construction and compiler receipt](compiler-receipts/47488704765.json) · [Canonical exclusion](compiler-receipts/47489056433.json) · [Exact-correction analysis](independent/EXACT_CORRECTION.md) · [Nearby triangular targets](isolated-output/ISOLATION.md)

## Polynomial and decimal restrictions

For any nonmonomial polynomial Q with nonnegative integer coefficients, zero constant term and leading coefficient not divisible by 20, only finitely many triangular inputs can have D(m)=Q(10^k). W53's inverse rigidity reduces unbounded solutions to a rational square polynomial. Every nonconstant coefficient of its root is divisible by 40 over ℤ[1/3]. Comparing the upper coefficients forces divisibility by 1600, and the decimal input-length condition handles the leading coefficient. In particular, for S with S(0)=0 and leading coefficient not divisible by 10, the triangular outputs T(2S(10^k)) have only finitely many triangular preimages at fixed S, irrespective of degree or number of terms. The obstruction uses W53's paper-level p-adic Subspace Theorem argument. It gives no uniform bound when S varies.

[Polynomial obstruction and proof](sparse-targets/POLYNOMIAL_OBSTRUCTION.md) · [Three kernel-checked decimal lemmas](sparse-targets/head-receipt.json) · [Exact test controls](sparse-targets/receipt.txt)

The set of triangular output indices j≤J achievable by D(m) for an arbitrary decimal input satisfies O(J^log₁₀(8.952455)); this is a zero-density upper bound. A 31-state decimal automaton and rationally certified row weights give the word-growth bound. A leading-prefix estimate transfers the result to j. Separately, prescribing both ends of D(T(n)) constructs many genuine triangular inputs with partial matches to one triangular target for each length.

[Output-index counting proof](digit-language/OUTPUT_INDICES.md) · [Kernel-checked cover of all physical words at every length](digit-language/Enumerate.lean) · [Cover proof receipt](digit-language/physical-cover-receipt.json) · [Prescribed digits](prescribed-digits/RESULT.md) · [Multiplicity](prescribed-digits/MULTIPLICITY.md)

For independently varying exponents, the targets T(2(10ʳ+10ˢ)) allow only finitely many exponent pairs 0<r<s≤Kr for each fixed K. For each fixed lower exponent r, only finitely many s can occur at all. Thus an infinite sequence of distinct exact exponent pairs would require both r→∞ and s/r→∞. The argument combines two applications of the p-adic Subspace Theorem with arithmetic exclusions on the resulting affine lines. If L is the input length, its excess w=L−2s must also tend to infinity, with w/s tending to zero. These asymptotic results are ineffective.

[Finite two-spike ranges](independent/TWO_SPIKE_FINITE.md) · [Subspace argument](independent/TWO_SPIKE_SLOPES.md) · [Rational-offset analysis](independent/TWO_SPIKE_OFFSETS.md) · [Input-length restriction](independent/TWO_SPIKE_LENGTH.md) · [Independent review](peer-review/TWO_SPIKE_PROOF_REVIEW.md)

The remaining two-spike regime was also tested directly. For r≥2, s>2r and w=L−2s≥2, the 42 physical signed digit paths eliminate 5,776,368 of the 5,832,000 residue triples (r,s,w) modulo 180. The conclusion covers unbounded exponents. Across 45,162 distinct targets in the explicit box 2≤r≤40, 2r<s≤1200 and 2≤w≤64, none of 119,498,652 path/length choices gave a triangular input. There were 123,164 exact arbitrary-precision square tests after necessary congruence filters.

[Digit-path search and commands](two-spike-search/SEARCH.md) · [Exact search output](two-spike-search/exact-receipt.json) · [Residue-screen output](two-spike-search/periodic-receipt.json) · [Independent C++ bit-for-bit verification](two-spike-search/independent-period-receipt.json)

## The registered two-block reduction

Of the 3,043 reduced positive increment ratios smaller than one with denominator at most 100, 2,980 fail necessary conditions for the registered two-block construction, uniformly in its widths. The 63 remaining cases have explicit eventually periodic digit words satisfying the tested limiting slope and 2- and 5-adic square conditions. A local square test does not certify a rational square or produce a three-sample seed. The independent census found one structurally compatible starting pair, 21 and 2211. Its forced third input 222111 has D=100, whereas the prescribed output is T(34)=595.

[Locally admissible cases and independent replay](discrepancy/LOCAL_ENDPOINTS.md) · [Repeated-block modular exclusions](discrepancy/RECURRENT_ENDPOINTS.md) · [Three-sample search](independent/WIDE.md)

A second classification applies directly to the full equation D(T(n))=T(j). On a centered line v(2j+1)=u(2n+1), the decimal digits must form an accepted word of a finite graph. Across 1,003 reduced odd ratios 0<u/v<1 with v≤100, 993 complete line classifications gave 18 positive pairs in total. The line u/v=1/41 was subsequently excluded modulo 3, giving 994 classified lines with the same total. These bounds hold at all input sizes on the indicated lines. Conversely each of the nine remaining lines admits arbitrarily large physical words passing both triangular congruences for each fixed modulus. The candidate word may depend on the modulus. This classification and the H2 increment classification concern different equations.

[Centered index lines](discrepancy/CENTERED_CYCLES.md) · [The additional 1/41 exclusion](discrepancy/CENTERED_MODULAR.md) · [All-moduli witnesses](discrepancy/CENTERED_ALL_MODULI.md)

## Next mathematical obligation

An actual unbounded collection of complete matches, or a valid full seed for the accepted reduction, is required for an upstream proof. Candidate constructions must satisfy the input square condition, both output and input decimal identities, and the middle digits simultaneously. The 63 locally admissible H2 slopes remain candidates. For the two-spike target, the unresolved range has r→∞, s/r→∞ and w→∞ with w/s→0. The displayed modular masks provide exact reproducible filters in this range. The proofs above allow a successor to skip the excluded classes and distinguish elementary or kernel-checked results from those using the Subspace Theorem.
