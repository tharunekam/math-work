# Positive rational rows on the Fermat cubic surface

Each row `a b c d` denotes the three positive rational roots `a/d, b/d, c/d` with primitive integer coordinates ordered as `a<b<c<d`. Their cubes sum to one. The catalog contains **203,508 distinct rows**. Of these, **201,694 have primitive denominator greater than 2,500**, beyond the coordinate cutoff of the earlier line-sum-one bounded catalog. This comparison uses that catalog’s explicit cutoff. Individual rows can also arise from other constructions.


## Search result

No pair of distinct catalog rows has three positive rational cube complements. The 203,508-row search covers **124,245,907,668** relative arrangements. The first two prime filters retained 1,876,406,700 arrangements, and the first seven retained 25,926. The exact integer checker tested all 25,926. Of the 7,788 having three positive residuals, 7,785 had zero cube residuals and three had exactly two. None had three. The twelve-prime test also left zero survivors. Each of the three two-cube cases uses exactly five distinct positive roots in its eight filled seats. The files `pair-partials.json` and `check-partials.cjs` give their common-denominator coordinates and direct verification against the catalog. These partial counts concern the seven-prime survivors only.

An independent bitset implementation in `independent-full-replay/` generated the same complete row set, tested all arrangements and eliminated all of them with 19 primes. Its own first seven filters retained 210,376 candidates. It retained and recovered 38 injected cyclic completions, with denominator divisibility by each of its 19 filter primes represented. The two generators produced identical canonical CSV after numeric sorting by (d,a,b,c), SHA-256 `7360598e92873ba99f7b2a09c79cc9ba1cb9b0c3f68e037aac3dcf1163ae43b2`.

## Files and reproduction

* The ordered TSV shards in `catalog/` contain all rows with no heading. Concatenation in filename order is exactly the output of `node surface-search.cjs --catalog`.
* `catalog-stats.json` records generator counts, primitive integer checks, the maximum-height row and two exact same-row cyclic controls per row. `catalog-digest.txt` gives the SHA-256 of the concatenated TSV. `sample.tsv` contains a selection with zero-based row indices.
* `pair-search.jsonl` gives one receipt for each half-open interval of anchor indices, followed by their aggregate. `node surface-search.cjs --search` reproduces the receipts. A range and chunk size may be supplied, for example `node surface-search.cjs --search 0 8192 8192`.
* `node surface-search.cjs --stats` rechecks every surface identity, every primitive gcd and the two cyclic controls per row. `node surface-search.cjs --digest` hashes the full ordered TSV. The script uses standard Node.js and has no package dependencies.
* `independent-small-replay/` contains a separate literal integer check of all 3,291,768 row-pair permutations in a 1,048-row chord subcatalog. It also contains an independently implemented tangent check on the portion with height at most 2^51.

## Constructing the rows

Use homogeneous coordinates on the signed cubic surface F(P) = P₁³ + P₂³ + P₃³ + P₄³ = 0. The seed search enumerates signed primitive points with nonzero bounded coordinates, up to coordinate permutation and overall sign, omitting two opposite cancelling pairs. Positive pair sums meet positive pair sums for the two-plus-two sign pattern. For the three-plus-one sign pattern they meet positive cube differences. An output with three coordinates of one sign and the fourth of the opposite sign gives a positive row after primitive normalization and sorting. Rows with repeated positive roots are discarded.

For a chord, take two seeds P,Q, independently allowing all relative coordinate permutations. Write A=ΣPᵢ²Qᵢ and B=ΣPᵢQᵢ². Expanding F(uP+vQ) gives 3uv(uA+vB), so BP−AQ gives the residual intersection. The implementation skips zero coefficients, which give an endpoint or a line contained in the cubic. At seed bound 200, the 157 seeds supply 297,672 chord presentations and 148,351 distinct retained rows. Before normalization every coordinate has magnitude at most 8×200⁴, within the exact integer range of JavaScript Number.

For a tangent, choose a seed P of bound 100, drop one coordinate o and use one of the other three as pivot t. Let i,j be the remaining indices. The first basis vector has coordinates Pₜ² at i and −Pᵢ² at t, divided by their gcd. The second uses j in place of i. All unspecified coordinates vanish. For V=mU+nW, both generators satisfy ΣPᵢ²Vᵢ=0. The 168 primitive slopes per chart have |m|≤11 and 1≤n≤11, together with (1,0). Expanding F at P gives residual intersection F(V)P−3(ΣPᵢVᵢ²)V. Exact BigInt arithmetic is used throughout the tangent calculation. The 129,024 directions produced 55,258 distinct retained rows. Exactly 101 also occurred among the chord rows. The 7,260 tangent rows above 2^51 retain exact decimal representations in the implementation.

For each row the verifier checks the strict coordinate inequalities, primitive gcd and defining cubic equality. Cyclically permuting the three roots in two opposite orders produces two degenerate Latin squares. The verifier recovers each prescribed complementary root by an integer cube-root calculation. These controls deliberately repeat roots and are counted separately from candidate grids.

## Pair search and coverage

For each pair of different catalog rows, fix the coordinate order of the lower-index row and test the six relative permutations of the other. This represents every arrangement up to swapping the two rows and permuting columns. A grid with nine distinct roots must use two different sorted rows. With N rows there are 3N(N−1) orientations. The third row can have arbitrary positive rational roots.

For a prime not dividing a row denominator, record the three cubes of its normalized coordinates modulo that prime. Two such signatures are compatible only if all three column residuals of one minus the two entries are cubes in the residue field, including zero. A denominator divisible by the prime contributes an unrestricted signature. The first two primes index the oriented rows into buckets. The next five test each bucket survivor using exact residue tables. The optional five further primes contribute a diagnostic count. Every seven-prime survivor receives exact integer tests, including those rejected by a later prime.

If the two denominators are d,e, put H=de and multiply the two rows by H to give integer root triples A,B. The possible third entry in column i has cube (H³−Aᵢ³−Bᵢ³)/H³. It is a positive rational cube exactly when the numerator is a positive integer cube. The forward implication follows because a rational number whose cube is an integer is itself an integer. The implementation checks positivity, takes an exact BigInt integer cube root and verifies its cube by multiplication. Any three such complementary roots automatically give a third row of cube sum one, because the first two cube sums are already one. A witness additionally requires nine distinct integer numerators on the common denominator.

The search is finite over its generated rational first and second rows. The underlying surface has more points, and a general rational common line sum need not be a rational cube.

## An infinite positive family inside the tangent construction

Take P=(3,4,5,−6) and V(t)=(25t,25,−9t−16,0). In the displayed tangent formula, each coordinate of R(t) is a polynomial in t of degree at most three. Direct substitution at t=−1 gives R=(345471,−347872,95305,2058). Its three positive coordinates are distinct, so the same signs and ordering persist throughout an open interval around −1. The quotient R₄/(−R₂) is a nonconstant rational function. At −1 it is positive, whereas at 0 it is negative and defined. On a sufficiently small interval around −1 this quotient is the smallest normalized positive coordinate. A nonconstant rational function takes each value at only finitely many parameters. Infinitely many rational parameters in the interval therefore give distinct primitive positive rows, and only finitely many can have bounded denominator. The finite search above used only the enumerated slopes. The file `positive-family.cjs` evaluates this family with exact integer arithmetic, and `positive-family.jsonl` records six values.
