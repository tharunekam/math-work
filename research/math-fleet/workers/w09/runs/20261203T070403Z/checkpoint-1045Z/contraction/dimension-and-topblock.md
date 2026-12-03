# Dimension replication and the original top-block quotient

These tests concern possible uniform proofs. They do not close the finite gap left by the large-dimension proof.

## Replicating each original input

Set N=t n and feed t copies of each z_i into F_N. Let X_i=z_i^t, A=(ΣX_i^n)/n and P=∏X_i, and write R_n for the original normalized RHS. Exact factorization of each repeated product factor gives

    F_N(z_1 repeated t times,…,z_n repeated t times)
        = A^(2tn−2) − P^(2t−2) R_n(X)^t.

Indeed each repeated factor equals z_i^(2t−2) times the corresponding n-dimensional factor in X. A direct t-th-power embedding would need A^((2n−2)t)−R_n^t; the respective extra factors are A^(2t−2) and P^(2t−2). This replication therefore does not furnish a downward implication. No alternative degree-lowering specialization giving coefficientwise descent is known here.

## A top-block contraction test

Put a=x_k and let the h=n−1−k largest coordinates be equal to b. The weighted divided derivative of the restricted F is the ordinary pair quotient Q between a and one distinguished b, evaluated with h−1 remaining b-coordinates. In the factorization of ../structural/TWO_CHAIN_REDUCTION.md consider one H-monomial H_s in which s complementary summands were chosen. The restored (positive) RHS pieces combine to

    (r+2s)(ab)^(r−1)H_s
    +(2+2s)ab P^4 H_s
    +2s P²(a^(2n)+b^(2n))H_s/(ab).

The last term is absent at s=0 and polynomial at s≥1. The subtracted term is 2n P²h_r(a,b) H_s. These follow by expanding H' termwise; a degree-s monomial in the H parameter contributes s times its original value divided by (ab)². The LHS power-sum quotient is unchanged.

The script topblock_orbits.py aggregates the original numerator orbits in lower-coordinate partitions, with a and upper plateau b separate (the pair remains symmetric when h=1). The restricted transport comparison asks for top-prefix dominance of donor shapes in the concatenated ordering b,a,sorted lower variables. This raw comparison fails in some odd dimensions, including (n,h)=(5,3),(7,4),(7,5). The exact positive differences are deficits of that transportation attempt only. They do not refute coefficient positivity of the original restricted quotient.

For independent sign factors, there is also an exact ordered split of each original RHS factor. With L=x_i^(2i), l=∏_{j<i}x_j², U=x_i^(2(n−1−i)), u=∏_{j>i}x_j², replacing (LU+lu)/2 by (L+l)(U+u)/4 increases the factor by (L−l)(u−U)/4≥0 coefficientwise. The separate coupling question for this strengthening is covered by the uniform investigation.

## The direct flattening difference is weaker than convexity of each pair derivative

Fix a block of g=h+1 top coordinates, one equal to a and h equal to a+v, with all lower coordinates ≤a in coefficientwise gap order. Compare the restricted F to F with all g coordinates replaced by their mean a+(h/g)v. Nonnegativity of this *difference* at every stage would suffice: after flattening, successive gaps among the remaining ordered blocks are positive linear forms, hence positive certificates compose. The all-equal endpoint vanishes.

Conditional on a fixed lower exponent profile and a fixed upper total E, the coefficient at v^p in the difference has the common factor (lower monomial)·a^(E−p) and a scalar factor. On the LHS, condition on c of its iid n-slot clusters hitting the upper block. Then E=nc and the scalar is

    A(c,p)=E binom(n Bin(c,h/g),p)−binom(nc,p)(h/g)^p ≥0.

For the inequality, take nc labeled Bernoulli slots partitioned into c sets of n: requiring all p marked slots to be high has probability (h/g)^(number of distinct sets), at least (h/g)^p. Summing over the marked subsets proves the formula. For the RHS, let ℓ be the common lower of its two exponent levels, and j be the number of high exponents among upper labels. Conditional on the fixed lower labels and j, each of the g upper inputs is equally likely to occupy a high-exponent position. Thus E=gℓ+2nj and

    B(ℓ,j,p)=(1−j/g)binom(E−ℓ,p)+(j/g)binom(E−ℓ−2n,p)−binom(E,p)(h/g)^p.

A term of zero probability is omitted even when its displayed upper binomial index is negative. If j=0 or g, all upper exponents are equal: choosing p positions without replacement from the E upper slots puts every one in the h favored inputs with probability at most (h/g)^p. Therefore B≤0 in those cases. At p=0,1 both contrasts vanish. At p=2,

    A=cn(n−1)h/(2g²),
    B=[4n²(j/g)(1−j/g)−Eh/g²]/2.

The remaining sum compares these upper scalar contrasts with different distributions of lower monomials. No uniform comparison was proved.

### Conditional top-block comparison when upper degrees match

For every g≥36, c≥2g−2, and j=0,…,g, let p=j/g. The convex-order comparison

    Bin(c,1/g) ≥_cx c/g + 2(Bern(p)−p)

holds. For c=2g−2 the target's actual support is contained in [0,4], since its nonconstant cases have p between 1/g and 1−1/g, and its mean is μ=2−2/g. The centered binomial increases in convex order on adding independent centered trials, so it suffices to prove the assertion at this base c. On each unit interval the binomial put function is affine and the target's put function convex, so only integer strikes k=1,2,3 are nontrivial. For a=(1−1/g)^(2g−2) the binomial puts are respectively a, 4a and (9−1/(g−1))a, from the first three binomial atoms. The competing centered two-point put at strike k, maximized over all continuous p∈[0,1], is (k−μ+2)^2/8 for |k−μ|≤2: in the interior region its formula is (1−p)(k−μ+2p), a concave quadratic; when the whole support is in the put the value is k−μ and obeys the same bound.

For g≥64 one has 2/g≤1/32, and a≥324/2401 from the scalar-base proof. Consequently the puts exceed (k+1/32)^2/8 for k=1,2,3 individually, using 9−1/(g−1)≥8.9 for the third. Exact comparisons at every discrete j and every strike in dimensions 36 through 63 appear in topblock-conditional-exact.jsonl, as computed with exact fractions by topblock_conditional.py; the order fails at g=35,j=26,k=1. At base c or larger, affine shifts by the mean preserve convex order.

It follows in the flattening notation above that whenever donor and recipient top totals match, E=nc=gℓ+2nj, with g≥36 and c≥2g−2, one has A(c,powers)≥B(ℓ,j,powers) for every integer exponent. The low distinguished coordinate on the RHS has random exponent ℓ+2n Bern(j/g) with mean nc/g, and the corresponding donor low exponent is n Bin(c,1/g); use the convex test x↦binom(E−x,powers) at integral arguments. The convex piecewise-linear interpolation on integer x applies, since n Bin(c,1/g) and ℓ+2n Bern(j/g) are integers in the matched application.

This diagnoses some uniformly comparable conditional classes. The full expansion generically has different upper totals and lower exponent profiles, so this lemma alone does not establish a flattening inequality.
