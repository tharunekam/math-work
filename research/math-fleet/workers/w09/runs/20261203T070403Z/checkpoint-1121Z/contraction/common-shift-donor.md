# A deterministic comparison using a common translation and sorted upper exponents

Let m=n−1, r=2m, D=nr, and introduce independent variables u_i (1≤i≤m) and a common z by x_0=z and x_i=z+u_i. In the final coefficient comparison the u_i form an ordered gap chain. The two original polynomial blocks are L=(Σx_i^n/n)^r and R=2^(−n)∏_i(x_i^r+∏_{j≠i}x_j²). Write L[d] and R[d] for their coefficients of z^d, polynomials in the upper u_i. All polynomial comparisons involving symmetric monomial means are after the upper ordered substitution.

For each h between 0 and m there are two normalized RHS classes, indexed by t=0,1. Choose the complementary term on exactly h of the upper factors. Choose the complement at the minimum if t=0, and its pure power if t=1. With c=2^(−n) binom(m,h), the class contributes

    c z^a S_β(u+z),   a=2h+t r,

where S_β denotes the normalized symmetric monomial mean, and the exponent partition on the m upper coordinates has m−h high parts and h low parts

    β_high=2n+2h−2t,     β_low=2h−2t.

When h=0 no low entries occur. At h=m the high entries are absent. Each class is homogeneous of total degree D.

Let A(u) be a symmetric subpolynomial of n^(−r)(Σ_{i=1}^m u_i^n)^r with nonnegative coefficients, A(1)=M>0. Expand A(z+u) in z. Suppose every exponent vector α occurring in [v^a]A(v+u) majorizes β. The normalized mean on α dominates S_β by coefficientwise ordered Muirhead. Consequently

    [v^a] A(v+u) ≥ M binom(D,a) S_β(u).

This inequality remains coefficientwise true upon replacing all u_i by u_i+w with one common w: in upper cumulative variables it shifts just the first gap. Applying [w^(d−a)] for d≥a and Taylor's composition identity gives

    L[d] ≥ [z^d] A(z+u) ≥ M binom(D,a)/binom(d,a) [w^(d−a)] S_β(u+w).

Therefore the fraction of the full L[d] needed to dominate this RHS class is at most

    c binom(d,a)/(M binom(D,a)).

This argument does not assign the same donor resources more than once: if the sum of those fractions over all eligible classes is at most 1, summing the scalar fractions of L[d] proves L[d]≥R[d]. Classes with a>d have zero coefficient. The donor A and M may be chosen separately for each class.

## Support-only choice and a uniform positive fraction of all z-degrees

Take A to include all monomials of the indicated upper-only power sum whose number of nonzero upper exponents is at most g. Choose

    g=min(m, floor((D−a)/β_max)),

where β_max is the actual largest entry of β. Any surviving derivative exponent has support ≤g and degree D−a, and therefore majorizes β: its largest j≤g entries average at least (D−a)/g≥β_max, while all prefixes of length ≥g have the full sum. If g=m because of the cap and (D−a)/m equals β_max then all β entries are equal and the same conclusion holds. The donor mass is at least (g/n)^r by retaining monomials supported on any one fixed set of g upper inputs.

For every class, β_max≤2(n+h) and D−a≥2(n−1)²−2h. Thus

    g ≥ n²/(n+h)−3 ≥ (n²/(n+h))(1−6/n).

The first lower bound is at most m, so the cap does not affect it. For n≥24 this implies

    M^(−1) ≤ (1+h/n)^r (1−6/n)^(−r) ≤ exp(2h+16),

using −log(1−x)≤x/(1−x). For d≤D/3 and a≤d, binom(d,a)/binom(D,a)≤(d/D)^a≤(1/3)^(2h). Summing the class costs gives

    Σ cost ≤ exp(16) ((1+exp(2)/9)/2)^m ≤ exp(16)(15/16)^m.

Here exp(1)≤11/4 implies (1+exp(2)/9)/2 ≤265/288<15/16. At n≥257 one has m≥256, so (15/16)^m≤exp(−m/16)≤exp(−16). Thus **all coefficients of the original G with y_0 exponent d≤D/3 are nonnegative for every n≥257**. Finite exact donor budgets can extend this conclusion to smaller n.

## Improved single-breakpoint donor (root suggestion)

An upper exponent α of total D−a majorizes the two-level β precisely when its bottom-h sum is at most h β_low; cumulative sorted sums are concave, and checking β's one interior breakpoint suffices. Write K for the occupancy vector of r independent uniform draws among the m upper labels. If

    sum of smallest h coordinates of K ≤ h(2h−2t)/n,

then nK has bottom-h sum no greater than h β_low. Removing any a units when translating by v cannot increase the bottom-h sum. Thus every resulting exponent majorizes β. In particular the SAME donor event

    B_h(K) ≤ 2h(h−1)/n  for all 1≤h≤m−1

works simultaneously for every (t,h); the endpoints h=0,m have rectangular upper exponents and impose no event. If its occupancy probability is p_n, one may use the common mass M=(m/n)^r p_n. A lower bound on p_n is being investigated separately.

For x=d/D, the resulting sufficient global scalar condition is

    ((1+x²)/2)^m (1+x^r)/2 ≤ (m/n)^r p_n.

This follows by summing the exact ratio upper bound x^a against the binomial class weights. It can give a stronger range near d=D when a quantitative occupancy bound is available. It does not imply the full original conjecture for all d.

**Finite certificate for the remaining dimensions.** For 5≤n≤256 the file donor-n3-to-256.jsonl gives a passing budget at d=⌊D/3⌋ in every dimension; each cost was rounded upward to a multiple of 2^(−32) before summing. The largest rounded-up cost in this range is 3320690723/4294967296 at n=5. The checked budget is monotone in d. The donor mass was evaluated exactly as n^(−r) Σ_{j≤g} (m)_j S(r,j) with Stirling numbers of the second kind, using donor_certificate.py. For n=3,4 this particular numerical sufficient condition fails at d=⌊D/3⌋; the preexisting full exact expansions establish the coefficient claims in those two dimensions. Combining all three ranges establishes the stated one-third region for every n≥3. This remains a partial result for MO 121687.
