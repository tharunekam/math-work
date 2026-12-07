# Genuine terminal mass when the totient has a small odd part

Let 0<x<1, m squarefree, R_m=φ(m)/m>x, e_m=φ(m)−xm, T_m=m/e_m, h_m=log m/log T_m and V_j(m)=h_m^j/[e_m(log T_m)^2] for fixed integer j≥0. Write d=odd(φ(m)), the largest odd divisor. All estimates count actual m. There is no restriction on rank, eligible prime support, terminal horizon relative to the largest prime, or size of the last offset. They bound, in particular, every subtotal of genuinely deeply aligned prime successors under the original clipping. Constants in big-O may depend on x,j and on the fixed exponent C in an allowed cutoff D≤L^C.

**Rational centres.** For every reduced x=a/b and Y large, write L=log Y, M=1+log log(3D). Then

    Σ_(Y≤T_m<2Y, d≤D) V_j(m) ≪ D M log(2+M)/L²,       1≤D≤L^C.               (1)

No density assumption is used. In particular the complete sum of V_j over all large T_m with d≤log T_m/(log log T_m)^(1+ε) is finite for any ε>0. For growing cutoffs with D M log(2+M)=o(L) the subtotal through X is o(log log X). This last conclusion uses the condition uniformly on ordinary dyads, e.g. by taking their suprema. It excludes a positive normalized share at a finite positive derivative. Earlier W28 results give stronger pointwise near-gap restrictions in some sectors at x=3/4. The estimate here is a weighted enumeration for every rational centre.

There is a sparse-set version with no size cutoff on the odd parts themselves. In each rational time dyad prescribe any finite collection F_Y of odd integers, allowed to move with Y, and put B_Y=Σ_(d∈F_Y)(1+Ω(d))log(2+Ω(d)). If B_Y=O(L), the true dyadic mass from d∈F_Y is O_(x,j)(B_Y/L²), with the constant also depending on the constant in O(L). Thus B_Y=o(L) gives normalized little-o and Σ_i B_(2^i)/i²<∞ with B_(2^i)=O(i) gives absolute finiteness. A selected odd prime d, possibly far larger than Y, costs only O_(x,j)(L^(−2)) per dyad. Indeed the argument for (5) only needs (1+K)log(2+K)=O(L) to control the first z range. It never requires an upper bound on d or a lower starting exponent k. This is an upper for each prescribed collection, not an unrestricted sum over all odd primes.

**Real centres.** Assume bounded upper symmetric Euler density at x, hence the cylinder inequality T_m≪_x m log(2m) on positive labels. On the larger block L≤log T_m<2L, with 1≤D≤L, the actual mass satisfies

    Σ_(L≤log T_m<2L, d≤D) V_j(m)
       ≪ D log(2D)/L + 1/[1+log(L/D)].                                   (2)

For d≤(log T_m)^α with fixed 0≤α<1 the cumulative mass above a fixed starting time and through X is O_(x,j,α)(1+log log log X), using iterated logs only at large X. For d=o(log T_m/log log T_m) uniformly on these blocks it is o(log log X). At a finite positive derivative S_0(X) is asymptotic to a positive constant times log log X and h_m≥1−o(1) on large positive labels. Both statements are therefore o(S_j(X)) for its original eligible pool. The claims also apply to U by summing j=0 and j=1. Thus one may delete ALL these actual records from the registered short signed comparison or its previously matched complement while retaining the entire original real baseline: the absolute loss is o(S_U). No model mass needs to be assigned to this arithmetic sector. For any fixed terminal test bounded above by a constant times 1+h to the jth power and comparable to it on the eligible pool, the same statement follows with its own normalization. On any fixed bounded time interval, if unrestricted primes are being counted the condition d≤D alone need not make the set finite. The bounds on cumulative mass here start at a sufficiently large fixed time. For bounded starting intervals with fixed D, finiteness also follows from the same large-n residue estimate below (and finitely many small n).

**Moving dominant prime.** In each preceding consequence with d=o(log T_m), the cutoff may instead be imposed on the smallest ℓ-free part of φ(m) over ALL prime choices ℓ:

    min_(ℓ prime) φ(m)/ℓ^(v_ℓ(φ(m))).

Under the hypotheses in question, every odd base leaves a factor ≫_x log T_m in that cofactor. Below these cutoffs only ℓ=2 is possible, eventually. The rank argument establishing this assertion is given below. No restriction on the actual Euler defect is hidden in this reduction.

## The 2-adic residues of a totient fibre

Set n=φ(m)=2^k d and K=Ω(d), counted with multiplicities, with Ω(1)=0. For every integer z≥1 the number of possible residue classes of m modulo 2^z in this fibre, uniformly in k, is at most

    H(K,z)=[C(K+2)(z+1)]^(K+1)                                            (3)

with an absolute C. A factor 2 of m supplies at most two choices. Write each odd p|m as p=1+2^j v with j≥1 and v odd. If j≥z its contribution to the residue is 1. Among v=1 with j<z, primality forces j to be a power of two (an odd exponent factor gives a nontrivial factorization of 2^j+1). There are at most 2z possible subsets of these Fermat factors. This uses no assertion on unknown Fermat primes. Each remaining prime with j<z and v>1 consumes a nonempty group of the labelled odd prime factors of d, since the product of all v divides d. In h≤K ordered slots one has at most (h+1)^K choices for the odd parts, assigning each labelled factor to a slot or the remainder. The choices of low j are at most z^h. To check the exponent in (3), sum z^h(h+1)^K over h≤K and bound by (K+1)^(K+1)(z+1)^K. Multiply by 4z. This gives (3), after increasing C.

If Y≤T_m<2Y then m=nT_m/(1+xT_m) lies in an interval of length O_x(n/Y). Assume n≥c_x Y. This is automatic at rational x because e_m≥1/b and n>xm=xT_m e_m. It is also automatic at every real x on the part e_m≥1. Choose z=ceil(log₂(2+n/Y)). The interval contains O_x(1) representatives in each class mod 2^z, and also O_x(2^z) integers without restriction. Each representative has 1/e_m≤2Y/n≪_x2^(−z) and h_m≪_x1+z/L. Consequently at fixed n the V_j contribution is

    O_(x,j)( L^(−2) (1+z/L)^j min(1, H(K,z)/2^z) ).                       (4)

At a fixed d the number of k giving each z and n≥c_xY is bounded in terms of x (and b in the rational case), uniformly. Indeed n doubles at each increment and the associated n/Y interval has bounded ratio, with bounded small values handled by the positive lower bound. When z≥C₁(K+1)log(2+K) with C₁ sufficiently large absolute, log₂ H(K,z)≤z/2. This follows first at the lower threshold and then from monotonicity of log(C(K+2)(z+1))/z. The remaining tail in (4) is bounded by a constant depending only on j using (1+z)^j 2^(−z/2). Before this threshold z≪_C (1+log L)log(2+log L)=o(L) from d≤L^C. Thus the weighted total per d is

    O_(x,j,C)((K+1)log(2+K)/L²).                                          (5)

For d≤D, the averages of Ω(d) and Ω(d)^2 are O(M) and O(M²). Expand in prime-power divisibility indicators: distinct primes cost the product of reciprocal powers. Repetitions for one prime cost O(Σ_(p≤D)Σ_(j≥1) j/p^j)=O(M), by the prime harmonic sum. Since log(2+K)≤log(2+M)+K/M, (5) gives (1) and its real counterpart for e_m≥1. On Y=2^i the claimed absolute convergence follows from Σ_i (log log i)log(2+log log i)/[i(log i)^(1+ε)]<∞. The small-o conclusion follows by summing a uniform o(1/i) bound.

## Real near-integer anomalies

Suppose 0<e_m<1, L≤log T_m<2L, d≤D≤L. By the cylinder bound 1/e_m≪_x log(2m)≪L, log m≥L−O_x(log L) and h_m≪1. The possible exponent k is in an interval of length O_x(L). Group by dyads E≤1/e_m<2E so that 1≤E≤C_x L and each terminal costs O_(x,j)(E/L²).

For fixed k, every slope m/d is in the interval immediately below 2^k/x with displacement e_m/(xd)≤1/(xEd). Distinct terminals give distinct slopes because their equality gives equal Euler ratios, and the Euler product is injective on squarefree supports. To recall the elementary reason, cancel common factors of two supports. The largest differing prime divides one resulting cross product and cannot divide the other, whose shifted factors and remaining prime factors are all smaller. For denominators d<xE at most one slope occurs: the nonzero integral determinant of two distinct ones would have magnitude |d₂e₁−d₁e₂|/x<1. For H≤d<2H with H comparable to or larger than E, distinct slopes have separation at least 1/(4H²) and occupy an interval of width O_x(1/(HE)). There are O_x(1+H/E) of them. Grouping the remaining denominators dyadically gives O_x(1+D/E) possibilities at each k.

If k₂=k₁+h with h≥0, the exact integer cross determinant satisfies

    x(d₁m₂−2^h d₂m₁)=2^h d₂e₁−d₁e₂.                                    (6)

When E>C_xD this cannot be nonzero for h≤log₂(xE/(2D)), since both terms on the right belong to [0,x). If it vanishes, n₂/m₂=n₁/m₁ and Euler-ratio injectivity identifies the terminal itself. Thus across all d and k there are O_x(1+L/[1+log(E/D)]) terminals on these high dyads. For E≤C_xD sum the first count, O_x(LD/E) terminals on each dyad, giving O_x(D log(2D)/L) mass in total. For the larger E dyads the last bound gives O_x(1/[1+log(L/D)]+1/L), since Σ_(i≤b)2^i/(1+i)≪2^b/(1+b). If C_xD already exceeds the top E this part is empty. Adding the large-e bound (1) over O(L) ordinary T-dyads costs O_x(D M log(2+M)/L), within (2). Summing (2) on L=2^i proves the stated cumulative bounds including arbitrary cuts through a last block by positivity.

## Positive-rank separation at a density-bounded centre

The rational support-rank estimate of sharp-rational-gap.md, following Nielsen's Lemmas 1.2 and 1.4 (doi:10.1090/S0025-5718-2015-02941-X), gives 2^ω(m)≥log(1+xT_m)/log(a+1) for R_m>x: no prefix can equal x. The full real-centre rank bound was already proved by the block argument in ../prime-intensity-tilt.md and is discussed in ../rank-at-true-supporting-centres.md, which even permits the squared-logarithm cylinder variant. For self-containment, this alternate rank-envelope argument gives the positive side needed here at bounded upper density:

    log(2T_m) ≪_x 2^ω(m).                                                   (7)

Order p₁<…<p_r and take positive prefixes m_i, δ_i=R_(m_i)−x, T_i=1/δ_i, including the empty prefix. Let M_r be the supremum of log(2T_m) over positive squarefree labels of exact rank r, or zero for an empty rank. Start with finite M_0. If T_m≤2max_(i<r) T_i, log(2T_m)≤log2+max_(i<r)M_i. Otherwise δ_i−δ_r≥δ_i/2 for every proper prefix. The product-difference bound δ_i−δ_r≤Σ_(l>i)1/p_l≤(r−i)/p_(i+1) yields p_(i+1)≤2(r−i)T_i. Thus log m≤Σ_(i<r)M_i+log(r!). Put A_r=Σ_(i≤r)M_i. Applying the upper-density cylinder T_m≪_x m log(2m) proves by induction finiteness and

    A_r ≤ 2A_(r−1)+O_x(r log(2r)+log(2+A_(r−1))).

First bound log(2+A)≤A+O(1): iteration gives A_r=O_x(3^r), since the additive r log(2r) terms grow only polynomially. Substitute this back so the log term is O_x(r), then divide the recurrence by 2^r and sum the convergent series. This gives (7). In the initial coarse bootstrap the coefficient of log(2+A) from the cylinder is exactly 1 (or use any fixed exponential base larger than the resulting constant). Finally φ(m)=∏_(p|m)(p−1) contains at least 2^(r−1), including even m. For every odd prime ℓ its ℓ-free part is at least 2^(r−1), proving the moving-base corollary.

The rational Nielsen input is used only for the rational moving-base statement; (1) itself uses just the integer defect. Earlier W28 work includes the stronger fixed-non-Fermat-rank exclusions at x=3/4 in nonfermat-rank-gap.md, and separate estimates for fixed signed integer defects. Here the defect is unrestricted and the arithmetic mass is summed through the actual terminal horizon. The registered full-root derivative remains open on the complementary large-cofactor sector.
