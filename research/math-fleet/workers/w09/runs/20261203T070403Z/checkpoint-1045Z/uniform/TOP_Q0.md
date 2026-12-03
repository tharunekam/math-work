# Top-block certificates for the middle q=0 components of H2

This proof covers every q=0 component at every top merge with g≥40, and every middle q=0 component at every smaller top merge if n≥229. The complementary dense q=0 components are covered without a restriction on n by `TOP_DENSE_DOUBLE.md` with the improved cutoff below. Roots of the finite-dimensional exceptions below n=229 are handled separately.

## Definitions and the local ordered-coefficient criterion

Fix `n≥4`, `r=2n−2`, and a doubled subset size `s` with `b=r−2s` in `[0,n−1]`. Let `S,R` be independent uniform subsets of sizes `s,b`; label i has count `2·1_{i∈S}+1_{i∈R}`. In a top merge the predecessor is a, the upper g−1 labels are a+z, and the other n−g labels have inputs no larger than a on the ordered chain. Replace the whole group by its mean `a+pz`, `p=1−1/g`. Let `U,V` be the numbers of doubled and singleton subset labels inside the group. They are independent hypergeometric variables. Put `L=2U+V`. Conditional on U=u,V=v, the exterior subsets are independent and uniform subject to their sizes, independent of their interior subsets. On the predecessor the count is

    C=2 I+J,     I~Ber(u/g),   J~Ber(v/g) independently.

For d≥2 let

    D_d(u,v) = binom(L,d)p^d − E binom(L−C,d).

The z^d coefficient of the new RHS minus old RHS is `E[F_d(U,V)D_d(U,V)]`, where for `L≥d`

    F_d(u,v) = E[ a^(L−d) Π_{i outside} a_i^(2·1_{i∈S}+1_{i∈R}) | u,v ].

Set F_d=0 when L<d, since D_d also vanishes there. As a polynomial in the cumulative lower gaps, F_d is nonnegative and *coefficientwise nondecreasing* in each of u,v across the support rectangle. For an increase in u remove a uniformly selected external doubled label i, preserving a uniform smaller external subset, and replace its factor a_i² by a². This increases the polynomial because `a−a_i` is a sum of nonnegative gaps. An increase in v uses the same argument with a in place of a_i. The boundary from L<d to L≥d is also nondecreasing by nonnegativity.

Thus it suffices that the signed grid mass `Pr(U=u,V=v)D_d(u,v)` gives nonnegative total to every coordinatewise upper subset of the support. Every nonnegative increasing function on a finite poset is a positive combination of indicators of upper sets, by its level sets. At d=0,1 the coefficient differences are zero. For d>min(3g,r) both contributions are zero. Repeatedly merging the top group with its predecessor finishes the complete component coefficient inequality; see `TOP_Q1.md` for the iteration.

## Large g, reduction to two put gaps

Write `X~Bin(L,1/g)` for each local state, so `E binom(L−X,d)=binom(L,d)p^d` and `E X=E C=L/g`. For `0≤c≤L` and `d≥2`, direct second differences or the hockey-stick identity give

    binom(L−c,d) = Σ_{k=1}^{L−1} binom(L−k−1,d−2)(k−c)_+.

Use zero for a binomial whose upper argument is smaller than its lower argument. Each weight is nonnegative and nondecreasing as a function of L, including below its initial feasible value. For k≥3 the X-minus-C put gap is nonnegative because C≤3 and the means agree. Even when L<k, the displayed binomial weight is zero. The two gaps needing a comparison are

    Δ_1 = p^(2u+v) − (1−u/g)(1−v/g),
    Δ_2 = J_g(2u+v) − uv/g²,      J_g(m)=E(Bin(m,1/g)−2)_+.

The second formula uses equal means to switch from puts to calls. It is enough that each of the two signed measures `Pr(U=u,V=v)Δ_j` have nonnegative total on all upper sets, since the hinge weights multiply F_d by another nonnegative increasing factor. This stronger two-hinge criterion is used only for g≥40.

Put `t=s/n`, `z_0=b/n=2−2t−2/n` (distinguished from the polynomial increment z), and `ℓ=−g log(1−1/g)`. Then

    1 ≤ ℓ ≤ 1+1/[2(g−1)] ≤ 79/78         (g≥40).

The upper bound follows from `−log(1−x)≤x+x²/[2(1−x)]`.

### First put gap

On any nonempty upper tail of U, let T denote the conditional mean of U/g. We have T≥t. Jensen gives

    E[1−U/g | tail] / E[p^(2U) | tail] ≤ (1−T) exp(2ℓ T).

For V the corresponding quotient is at most `(1−Z) exp(ℓ Z)` with Z≥z_0. If the product of these two bounds is at most 1 for all `T≥t, Z≥z_0` in [0,1], the product signed measure satisfies the required upper-set order. In detail, let K_U,K_V be the separate maxima of the displayed expressions. Each one-dimensional weighted measure on the numerator side is dominated, on every upper tail, by the denominator-side measure multiplied by K_U or K_V. Iterating these inequalities against the sections of any nonnegative increasing two-variable function proves domination for the product measures. Independence of U,V gives precisely the Δ_1 claim when K_U K_V≤1.

The unconstrained maxima occur at `T*=1−1/(2ℓ)≤40/79` and `Z*=1−1/ℓ≤1/79`. If t<T*, then `1−T ≤1−t≤41/80` because `s≥(n−1)/2`, and `1−Z≤1−z_0≤99/1580`. Using `exp(3ℓ)≤(49/18)^3·26/25<21` gives a product strictly under 1. If z_0<Z*, then `1−T≤1−t=(z_0+2/n)/2≤(1/79+1/20)/2`, and the same bound 21 again gives a product strictly under 1. Here `e<49/18` follows from the exponential series, and `exp(1/26)≤26/25`.

In the remaining case the two maxima are at T=t and Z=z_0. For fixed n,

    (1−t)(1−z_0)=(1−t)(2t−1+2/n)≤(1+2/n)^2/8

by maximizing a quadratic. With x=1/n, the resulting bound for the product is

    e^(2ℓ) (1+2x)^2 exp(−2ℓ x)/8.

The factor depending on x increases for `0≤x≤1/g`, since its logarithmic derivative is `4/(1+2x)−2ℓ>0`. The maximum is at x=1/g. By the log upper bound already used, `2(g−1)(−log p)≤2−1/g`. Hence the entire product is at most

    (49/18)^2 (1+2/g)^2 / [8(1+1/g)] < 1.

The last expression increases with 1/g and is already strictly below 1 at g=40. This completes the first put test.

### Second put gap

The sequence `J_g(m)` is convex in the integer m: its forward difference is `Pr(Bin(m,1/g)≥2)/g`, nondecreasing in m. Put

    P=p^(2g),   A=P(2+2g/(g−1)),   B=1−P(1+2g/(g−1)).

Then A=J_g(2g), and B/g is its right slope there. The discrete tangent-line bound gives

    J_g(L) ≥ A+B(L/g−2).

For g≥40, `123201/960400=(18/49)^2(39/40)^2≤P≤9/64`. The lower bound uses `p^(g−1)≥e^(−1)≥18/49`, and the upper bound uses `p^g≤e^(−1)≤3/8`. In particular B>1/2, since `B≥1−(9/64)(1+80/39)>1/2`. Also `A≥4P>1/2` and `B≤1−3P`.

Set `T=U/g,Z=V/g`. The lower bound for Δ_2 is

    A−2B+2BT+BZ−TZ.

Fix any upper event E of positive probability. For each V with positive conditional probability, the section in U is an upper tail. Independence gives `E[T | V,E]≥t`. The coefficient `2B−Z` is nonnegative, so the conditional expectation of the displayed surrogate is at least `A−2B+2Bt+(B−t)E[Z|E]`. Moreover `E[Z|E]≥z_0`, as the conditional acceptance probability of E is increasing in V.

If t≤B, this lower bound is at least

    A−2B/n−t(2−2t−2/n)
    ≥ A−1/2−(2B−1)/n−1/(2n²) >0.

For the strict inequality put `P_*=123201/960400`; the lower bound obtained from `A≥4P_*, B≤1−3P_*, n≥40` is `270961/38416000>0`. If t>B, instead use `E[Z|E]≤1`, giving at least `A−B+(2B−1)t≥A−2B(1−B)≥A−1/2>0`. This completes the second put test and the large-g proof.

## Small g, simultaneous exact certificate for every n≥229

For the remaining `2≤g≤39` use the original D_d criterion directly. Set N=229. The dense-double result covers `34(s−1)≥31(n−1)` by the refinement below. In the middle range with n≥N,

    a=1/2−1/(2N) ≤ t ≤ c=31/34+3/(34N),
    z_0 ≥ a'=2−2c−2/N.

In particular `N a=114` and `N a'=(3N−37)/17=650/17>38`. Thus all upper coordinates through g are attainable by both actual hypergeometric marginals: `s≥g,b≥g`. The lower endpoint of either support may exceed zero.

We construct full-support positive integer reference weights `w_0,...,w_g` for each marginal, using the lower probability a for U and a' for V. In the following write a generically for either lower probability. The adjacent mass ratio of an actual `Hyp(n,g,nθ)` marginal, wherever both masses are positive, is

    (g−k)/(k+1) · (θ−k x)/(1−θ−(g−k−1)x),      x=1/n.

The last fraction increases with θ when the denominator is positive: the derivative's numerator is `1−(g−1)x>0`. Replacing θ by its known lower bound a preserves positivity of the denominator. At θ=a this is a linear-fractional function of x, monotone on each interval with positive denominator. Its numerator is positive on `0≤x≤1/N` because `N a>g−1`. Its minimum over the admissible x is at 0 or 1/N when both denominators are positive. If the denominator at 1/N is nonpositive, the minimum is at zero, since the quotient diverges upward at its positive pole. These bounds are exact rationals. Choose the reference adjacent ratio `w_(k+1)/w_k` equal to that minimum times `(g−k)/(k+1)`.

Consequently the ratio of the actual marginal mass to the strictly positive reference mass is nonnegative and nondecreasing on the whole grid 0,...,g, including its initial run of zeros if the actual support begins above 0. The absence of eventual zeros is essential and was checked above. Taking the product gives a nonnegative coordinatewise nondecreasing likelihood ratio for the actual joint law relative to the full-support reference product. Therefore, if the signed reference grid `w^U_u w^V_v D_d(u,v)` gives every upper set nonnegative mass, then the actual grid does as well: multiply any upper-set test function by that increasing likelihood ratio before applying the reference-grid certificate.

For reproducibility, `top_boxes.py 229 2 39` computes the exact reference weights by rational successive ratios and common integer scaling. The local density supplied to the dynamic program is `g^(d+2)D_d(u,v)`, explicitly

    (g−1)^d g² binom(2u+v,d)
      − g^d Σ_{i,j=0,1} w_i(u) w_j(v) binom(2u+v−2i−j,d),

where `w_0(u)=g−u,w_1(u)=u`, similarly for v. Negative or infeasible binomial coefficients mean zero.

Each upper set on the grid selects a terminal segment of each successive u-row, whose starting v-index is nonincreasing as u increases. Include the all-empty segment with starting index g+1. If H_i(j) is the minimum signed mass through i rows with last starting index j, the recurrence adds the current row-tail mass to `min_{k≥j}H_(i−1)(k)`. For the initial empty row, zero at every j is valid. Minimize over all final j. This enumerates all upper sets including the empty set. Nonnegative minimum is therefore equivalent to the required order. Cases with pointwise nonnegative local density can be skipped.

The receipt `top-boxes-n229.jsonl` records successful certification of all 38 values of g, checking all d=2,...,3g. Each used the entire parameter interval `[114/229,3551/3893]` in a single box, without subdivision. This one exact calculation covers every integer n≥229 and s in the stated middle interval. In combination with the large-g proof, q=1 proof, and dense q=0 proof, it proves the coefficient inequality for every H2 component separately for all n≥229.

## Dense cutoff refinement

In `TOP_DENSE_DOUBLE.md`, write `ρ=(s−1)/(n−1)`. Its proof only requires

    [1+(1−1/g)^(2g)] [1+2ρ(g−1)] ≥ 2g−1

for each integer g≥2. This holds already for ρ≥31/34: at g=2 equality holds for ρ=31/34, at g=3 direct substitution gives the inequality, and for g≥4 monotonicity gives `(1−1/g)^(2g)≥(3/4)^8>1/10`. Thus `[1+(1−1/g)^(2g)] [1+2ρ(g−1)] ≥(11/10)[1+(31/17)(g−1)]≥2g−1`. This is the dense cutoff used by the reference boxes.
