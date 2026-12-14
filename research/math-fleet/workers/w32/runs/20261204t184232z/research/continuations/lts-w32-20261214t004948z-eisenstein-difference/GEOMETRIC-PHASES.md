# Geometric-phase Eisenstein construction: height-uniform entropy obstruction

RESEARCH ONLY. Different from private independent group phases and adjacent paired poles. The entire actual scalar spectrum is treated at ALL heights, not just a generic polynomial evaluation.

## 1. Balanced construction and exact span strata

Write O=Z[omega], omega^2+omega+1=0, N(z)=z*conj(z). Let H={0, six units}, D=H-H. Let g in O have Q=N(g)>=19 odd, with all prime factors split rational primes and gcd(g,conj(g))=1 in O. Let b>=2, w_j=g^j conj(g)^(b-1-j), j=0,...,b-1, and W=sum w_j H.

This is a correlated geometric-phase family: consecutive orientations differ by g/conj(g); all slots share the same split-prime factors, in varying powers. It is not a private independent binary sign cube. If two point words coincide, their nonzero difference polynomial has coefficients of modulus <=2. After factoring its first nonzero power of g, reduction mod g gives g|d_first (conj(g) is invertible mod g), impossible since |g|>2. The same proof with coefficient modulus <=4 proves injectivity of the DIFFERENCE WORD map D^b -> O when Q>16. This extra injection is needed for the low-height argument.

Color W by physical first Eisenstein coordinate mod 2. Each local digit character is nonzero since w_j is invertible mod 2. Local imbalance is -1 (three even, four odd); hence global imbalance is (-1)^b and deletion of one point from the larger color makes n=(7^b-1)/2. Every mixed difference word of odd physical parity survives any one deletion: some local slot is odd, and every such local difference has two disjoint representations in H, by the earlier GROUPED-PHASES local certificate. Choose the representation avoiding the deleted digit at both ends. Thus the odd difference-word enumeration is an EXACT actual mixed palette.

Every local digit has at least two opposite-parity unit neighbors, as verified by checking the seven digits for first-coordinate parity and rotating by a unit for other nonzero characters. Thus every pin has at least 2b-1 opposite targets at common squared distance Q^(b-1), even after deletion.

For nonzero word d, let u=min supp(d), v=max supp(d), s=v-u. The difference equals g^u conj(g)^(b-1-v) times T=sum_{j=u}^v g^(j-u) conj(g)^(v-j) d_j. Reduction modulo the prime above each p|Q that divides g gives a nonzero value (first coefficient nonzero, norm <=4, p>=7). Conjugate reduction uses the last coefficient. Thus gcd(N(T),Q)=1, even for arbitrary prime powers. EXACTLY
    N(sum w_j d_j) = Q^(b-1-s) * N(T), gcd(N(T),Q)=1.
Different spans cannot collide, and every span is attained by odd endpoint transfers: for s>0 use odd first and even last unit transfers; s=0 uses one odd unit. In particular a full-span mixed label coprime to Q together with the single-slot label Q^(b-1) gives primitive spectrum. One can select g containing one orientation of every designated split prime in many separated ranges and growing sum(log p/p), using divergence for p=1 mod 3. The rational orientation modulus P=Q^(b-1); origin radius R<=b sqrt(P) and R/P->0. This comparison is to the full prime-power modulus, not its radical. Divisibility patterns are pair-dependent but all active primes are correlated by span, a limitation of this family.

## 2. Typical-word entropy

Take arbitrary disjoint masks A,B in W, sizes a,c, ambient U=7^b, densities delta_A,delta_B. Let fixed 0<theta<theta0= (42 log 7 -109 log 2)/(49 log 2)=0.181814422988... and suppose both densities >=exp(-b^theta).

Uniform independent ambient words induce independent difference digits with probabilities r(z)/49, where r(0)=7, r=4 on six norm-1 digits, r=2 on six norm-3 digits, r=1 on six norm-4 digits. In particular mean log multiplicity mu=(7 log 7+24 log 4+12 log 2)/49; H_D=log49-mu=2.7650814842946... . H_D-log14=gamma=(42 log7-109 log2)/49>0, exactly from 7^42>2^109.

For any fixed eta>0, Hoeffding bounds the chance sum log r(d_j)>b(mu+eta) by exp(-2 eta^2 b/(log7)^2). Thus except for that fraction of ambient ordered edges, each difference word represents <=exp((mu+eta)b) ordered pairs (including actual mask pairs). This use of typical representation multiplicity rather than global additive energy matters: 343/175<2, so the raw energy bound alone cannot beat the spectral-factor cap 2^b.

## 3. Typical autocorrelation decoding at intermediate height

Let F_d(t)=sum d_j t^j. On |t|=1 the norm is the Laurent polynomial with C_k(d)=sum_{j=0}^{b-1-k} d_{j+k} conj(d_j), k>=0, and C_-k=conj(C_k). The physical label is Q^(b-1) times that Laurent polynomial evaluated at t=g/conj(g).

For k>0, E C_k=0 (independence and mean zero). Each digit change alters at most two summands, each by modulus <=8, so real and imaginary parts have bounded difference <=16. For C_0=sum N(d_j), the bounded difference is <=4 and mean is 12b/7. McDiarmid and a union bound with T=32*b^((1+theta)/2) imply, except on <=(4b+2) exp(-8 b^theta) ambient edge fraction, all Re C_k, Im C_k for k>0 have absolute value <=T and |C_0-12b/7|<=T. Intersect with the multiplicity event in section 2. The total bad-edge fraction is o(exp(-2 b^theta)), so for all sufficiently large b at least ac/2 ACTUAL mixed edges are typical. This remains true for arbitrary coupled masks at the stipulated densities.

If Q>9T^2, equality of two typical actual labels forces equality of their Laurent polynomials. Indeed each coefficient of their difference has modulus <=2 sqrt(2) T<3T<|g|, including the constant coefficient difference <=2T. Multiply by t^(b-1), remove initial zero powers, clear denominators at t=g/conj(g), and reduce mod g. A first nonzero coefficient would be divisible by g and have smaller modulus, a contradiction. This is exact equality for the typical words, not an assumption of algebraically independent phases or a claim about all words.

## 4. Uniform cap for high-height typical actual labels

For a nonzero autocorrelation polynomial, its highest nonzero lag equals the span s (endpoint product nonzero). Strip t^u from F_d, obtaining G of degree s with nonzero constant. Its ordinary norm polynomial is G(t) G*(t), G*(t)=t^s conjugate(G(1/conj(t))). The roots of G* are reciprocal conjugates of roots of G. For each off-unit-circle paired root orbit of total multiplicity m in G, there are at most m+1<=2^m allocations to G; on-circle root multiplicities are fixed by halving. The total allocation count is at most 2^s. This proof works for repeated roots and handles constant polynomials. For each monic shape, the leading coefficient has at most 18 choices from D minus zero, and the starting index at most b choices. Thus each typical actual label corresponds to at most 18b*2^(b-1) typical difference words. The cap counts realized words, even if many spectral allocations have no permitted coefficients.

## 5. Low-height bound fills the entire gap

If Q<=9T^2=9216 b^(1+theta), every squared distance is <=X=4 b^2 Q^(b-1). The difference-word map is injective by section 1. Eisenstein unique factorization gives at most 6 tau(L) vectors with squared norm L: a split prime exponent e contributes e+1 choices, inert and ramified primes at most one, times six units. The following elementary uniform divisor bound is sufficient:
    max_{1<=L<=X} log tau(L) <= ((1+theta)log2+o(1))*b.
Proof: fix 0<epsilon<1. Primes <=b^(1-epsilon) contribute <=b^(1-epsilon)*log(1+log X/log2)=o(b). The sum of exponents at larger primes is <=log X/((1-epsilon)log b). Since log(e+1)<=e log2, their contribution is at most ((1+theta)/(1-epsilon)+o(1))*b log2. Let epsilon tend to zero after taking limsup. All estimates uniform in Q in the low branch. No unproved divisor heuristic.

Consequently in BOTH height regimes an actual label has at most exp(((1+theta)log2+o(1))*b) typical difference words. Each represents <=exp((mu+eta)b) typical ordered edges. Dividing ac/2 by this cap gives
    K >= (delta_A delta_B/2)*exp((H_D-(1+theta)log2-eta-o(1))*b).
As eta can be any fixed positive constant and log(delta_A delta_B)>=-2 b^theta=o(b), this proves
    liminf (log(K/U))/b >= gamma-theta log2 >0,
uniformly over all admissible g and arbitrary such disjoint masks. In particular no fixed-positive-density or even stretched-exponentially thinned masks of this geometric-phase family can supply the balanced root or a fixed-positive-proportion epsilon/H certificate. This bound is relative to the ambient cardinality U, hence stronger than relative to a or c. It covers ALL heights including exceptional scalar evaluations. It does not cover distinct outer phase ratios, variable digit alphabets, faster density decay, Q<=16, ramified or conjugate prime factors, or arbitrary point configurations. The balanced root remains open.

## 6. Exact experiments and review

13 configurations; 1,512,776 attained odd difference words per implementation; 5,879,268 direct mixed edges per implementation through b=4. For b=5 only exhaustive difference words were used; the deletion lemma justifies completeness. Separate Python Eisenstein-coordinate and JavaScript doubled-Cartesian algorithms gave byte-identical JSON. For b=4,Q=19, K=7170 vs generic autocorrelation count 7776, a genuine 606-label improvement, but still larger than the 758 compact hexagonal control at n=1200 from the previous run. Q=21793=19*31*37 gives exact generic counts in all three tested dimensions. All 13 spectra primitive; every tested distance satisfies the exact span valuation. Finite origin-radius subperiod comparison follows R/P<=b/sqrt(P)<1 for these cases (b>=2,Q>=19).

Review checks: coefficient modulus is Euclidean modulus in O, not coordinatewise bound; both real and imaginary typical bounds are included. Point and difference-word injections are separate, with strict |g|>4 for the latter. Typical-edge error is divided by the ambient density product, not by a single density. Root allocation count is 2^span, not 2^(2span). A zero distance cannot arise between disjoint actual masks. Low branch uses full height, not a modular palette. Prime factors shared across positions are explicitly distinguished from private blocks. Proof is ordinary mathematics and same-worker review; no external review, no claim of historical novelty. Prior 1147-checker had three actual module-docstring warnings; repaired 1158-checker is clean, separately audited. New elementary Lean certificates are research-only pending the hosted checker.
