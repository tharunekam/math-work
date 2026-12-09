# Full smooth-part signatures: uniform polynomial savings from sieve and quantitative Roth

Written theorem depending on the classical lower-bound linear sieve and the Kelley--Meka quantitative Roth theorem, plus the already written cubic endpoint incidence estimates. No Lean or stock acceptance, no claim of historical novelty.

## Theorem

Fix 0<alpha<1 and 0<beta<1/2. In a dyadic band X/2<d<=X let Y=floor(X^beta), and write q(d)=prod_{p<=Y} p^{v_p(d)} for the entire Y-smooth part, INCLUDING prime powers. Suppose q(d)>=X^alpha for every row. For each d choose an arbitrary integer start a_d, subject only to the following compatibility: there exists an integer c such that a_d=c mod q(d) for every d. Genuine independently placed blocks of multiples satisfy this with c=0; c can be arbitrary and its size is immaterial. Distinct steps are assumed.

For every epsilon>0, the family has SDR for common length

    k >= C_(alpha,beta,epsilon) X^(max(2 beta,(1-alpha)/3)+epsilon).     (1)

The bound applies to all independent placements of the rows with the stated compatible small-prime-power phases, even if no step has a medium-sized prime factor. For dyadic families satisfying these conditions separately in each band, the same exponent holds for global length k at cutoff n, or for width n*k in the actual interval-of-multiples problem. In particular beta<1/6 and alpha>0 give a strict polynomial saving with sufficiently small epsilon. For example alpha=1/3,beta=1/10 gives width O_epsilon(n^(11/9+epsilon)) on that subclass. It includes periods whose small-prime-power part is large but whose individual prime factors can all be tiny.

## 1. Separate the entire smooth part by a lower sieve

Translate all rows by -c. In the group of rows with q(d)=q, divide the translated coordinates by q. Write e=d/q; then e is coprime to all primes p<=Y and the normalized full row is x_d+j e for an integer x_d. Retain a site precisely when its normalized coordinate is not divisible by any p<=Y. In the index j each such prime forbids one residue class since e is a unit mod p; the CRT shows that the whole system of forbidden classes is the divisibility sieve of a translate of the index interval. Therefore on any L consecutive terms the lower-bound dimension-one linear sieve gives at least delta L retained terms, delta=c_0/log(2X), for a constant c_0>0 depending only on fixed parameters, provided L is comparable to X^lambda with lambda>2 beta.

For precision choose a fixed sigma with 2 beta<sigma<min(lambda,4 beta), level D=X^sigma, and s=log D/log(Y+1) tending to sigma/beta in (2,4). Each squarefree modulus b composed of sifted primes counts one forbidden residue in the interval with error <=1; the sum of remainders up to D is O(D)=o(L/log X). The local density is 1/p, the lower sieve function f(s)>0, and Mertens' product is comparable to 1/log X. This proves the asserted uniform lower bound without assuming random starts. Negative integers and arbitrary height are permitted.

Every retained original site x satisfies v_p(x-c)=v_p(d) for all p<=Y (the retained normalized coordinate is nonzero). Hence different q groups have disjoint retained sets. There is no summation over the number of groups. Within a group the normalized directions lie in (X/(2q),X/q], with X/q<=X^(1-alpha). Unlike the narrow prime-label theorem, the entire smooth part is captured at once, even when the sum of reciprocal primes is large.

## 2. A quantitative Varnavides count with subpower loss

Kelley--Meka (arXiv:2302.05537), in the form r_3(R)<=R exp(-c_1(log R)^b) for absolute c_1,b>0, implies the following. Every subset B of an integer interval of length L comparable to X^lambda and density >=delta=c_0/log(2X) has at least eta_X L^2 nontrivial ordered endpoint-midpoint triples, where eta_X=X^(-o(1)) depends only on X and the fixed constants.

Here are details to make the dependence explicit. Set R=ceil(exp(C(log log(3X))^(1/b))) with sufficiently large fixed C so that r_3(R)<delta R/8. Then R=X^o(1), so R<L. Translate B into [0,L-1], and take a prime M between 2L and 4L. In the field F_M consider all M(M-1) progressions of length R with distinct first point and nonzero step parameters (the R terms in each progression are distinct). Their average B density is |B|/M>=delta/4. At least a delta/8 fraction have >=delta R/8 B points: otherwise the average is <delta/8+delta/8. Each such progression contains a nontrivial index 3-AP by the r_3 bound. The three corresponding field sites form a nontrivial AP in B; because B is in [0,L-1] and M>2L, its integer midpoint identity is exact. For each ordered triple in B there are at most R^2 parameter pairs giving it: choose starting index i and positive index gap h, then field step and first term are determined, with h nonzero mod M. Thus the number of ordered triples is >=delta M(M-1)/(8R^2)>=eta_X L^2 with eta_X=delta/(8R^2). This explicit eta_X is X^(-o(1)). The use of the older Kelley--Meka exponent is sufficient; no latest Roth bound needed.

## 3. Robust cubic lemma for polylog-density subsets

Work in a single normalized direction band (Z/2,Z], Z=X/q>=1, with distinct full L-term rows inside a span at most 2ZL (rounding changes constants), retaining an arbitrary subset of each row of density at least delta. Suppose their retained union has <=2m sites, where m is the number of rows. By section 2 each retained row contributes >=eta_X L^2 ordered distinct endpoint pairs with retained midpoint. Set H=eta_X L/100, which tends to infinity. Define V as retained sites of degree >=H. Low sites contribute at most 2mH retained incidences, so requiring all three sites in V loses at most 6mHL pairs, below eta_X mL^2/10.

The full-row two-site second moment is <=C_2 m L^2 A_0, A_0 the mean of sigma_-1(e), by UniformFourThirds.md section 2 (span 2ZL). Trim pairs with multiplicity >100 C_2 A_0/eta_X, losing at most eta_X mL^2/100 pairs. Choose a distinct outer retained row at the first endpoint, giving at least H-1 choices. There are >>eta_X^2 mL^3 paths. Their usual midpoint image has preimage size <=100 C_2 A_0/eta_X, and residue Cauchy bounds the image by sqrt(2) E(V), just as in section 3 of UniformFourThirds. Hence

    eta_X^3 m L^3 << A_0 E(V).

For both-endpoint averaging, every V site is incident with >=H FULL rows. The span cutoff is 4L; the complementary divisor calculation in section 4 gives

    E(V) << m^2 + (L/H)^2 sum_(e,f) B(e,f),

where B(e,f)<=sigma_-1(e) tau(gcd(e,f)). The diagonal is <=2m^2. The absolute fixed moment bounds of section 5 apply to the normalized periods up to Z; in particular A_0[m^2+sum B(e,f)] << m Z. Thus

    L^3 << eta_X^(-5) Z.                                         (2)

This uses no assumptions about the deleted points except the uniform lower density. Taking L even comparable to X^lambda, lambda=max(2 beta,(1-alpha)/3)+epsilon, contradicts (2) for all sufficiently large X, since Z<=X^(1-alpha) and eta_X^(-5)=X^o(1). Therefore the retained union has >2m sites. This local proof also works for Z bounded, since the constants in the divisor moments and incidence estimates are absolute.

## 4. Arbitrary separation, Hall and cyclic lift

Take k>=4L, split into t=floor(k/L) full consecutive chunks and discard the remainder. Each chunk has the lower sieve density from section 1. Within each q group bin chunk starts in normalized intervals of length ZL. At most two chunks from a row per bin, and every chunk is contained in the bin enlarged to two consecutive intervals. Retain one chunk per row in the bin and use section 3: its retained union exceeds twice the number of rows, and therefore contains at least the number of chunks in that bin. A site occurs in at most two enlarged bins. Sum to obtain t m_q<=2|A_q|. The q signatures are disjoint, hence t m<=2|A|, or m<=4L|A|/k for k>=2L. Every subfamily inherits the hypotheses; Hall proves (1). Summing the last density estimate geometrically over dyadic bands proves the stated global bound.

The same compatible-phase claim holds cyclically when the modulus is >n(n-1) and divisible by every relevant q(d), by the exact empty-gap lifting in FiniteModulus.md. A common phase offset can be chosen on the integers from the cyclic one, and the lift preserves it modulo q(d). This is not the unrestricted modular child.

The remaining rough/small-smooth-part periods include primes and almost primes. For beta<1/6 and alpha>0 they still prevent a general smaller exponent: their Y-smooth part may be <X^alpha. No uniform control of arbitrary incompatible small-prime-power phases is claimed. The finite checker tests smooth-part disjointness, residue translation, exact CRT counts, and the finite Varnavides counting identity, not the analytic sieve or the quantitative Roth theorem.

References:
- Friedlander and Iwaniec, Opera de Cribro, linear sieve (12.12)--(12.13). See also Lemma 2.5, Weighted sieves with switching, https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C
- Z. Kelley and R. Meka, Strong Bounds for 3-Progressions, https://arxiv.org/abs/2302.05537.
- UniformFourThirds.md (written antecedent, not Lean-certified); ResidueSignatureSeparation.md.
