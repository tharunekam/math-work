# Independent microscopic perturbations of every finite ordinary B₃ row

Let A⊂[1,N] be any ordinary B₃ set. Independently perturb each site a by an integer error. First suppose all errors are uniform in {0,…,K−1}, 1≤K≤N. Among the distinct resulting positions, let Z be the largest subset containing no two equal three-sums on **six distinct sites**. Every ordinary B₃ subset qualifies. Put

    T = (N log(2N))^{1/4} + (N/K)^{1/3}.

Uniformly over all genuine input donors, there are absolute constants B,c>0 such that Pr{Z>BT}≤exp(−cT) for large N. Hence, as soon as K→∞, with overwhelming probability every B₃ subrow has o(N^{1/3}) sites. This holds however slowly the allowed number of integer offsets tends to infinity. The original donor can itself have order N^{1/3} sites.

Here is a more general finite statement. Let q be any common integer error distribution on an interval of diameter ≤H, and suppose the original donor also fits in an integer interval of diameter ≤H (translation is harmless). Let β=max q(z). The errors may have different laws p_a, provided they are independent and p_a(z)≤B₀ q(z) for a fixed B₀. Then the same result holds with constants depending only on B₀ and with

    T = (H log(2H))^{1/4} + (Hβ)^{1/3}.

For z≥B T the upper-tail estimate can be strengthened to exp(−c z log(z/T)) by increasing B. The theorem is finite and requires a common dominating error law. No independence is assumed of the original site locations, which are arbitrary fixed integers.

## Convolutions of distinct anchors

Use a rational upper approximation to the common law so all arguments apply to a finite unweighted hypergraph. Let L=ceil((2+H)^3), replace q(z) by q'(z)=ceil(Lq(z))/L for z in its finite support, and put q'(z)=0 elsewhere. Its sum is ≤2 for large H, and its peak is at most β+1/L. For each a∈A introduce Lq'(z) vertices for option a+z, called copies of that option. Give each vertex weight 1/L. For a subset U of these vertices write S=|U|/L, and u_{a,x} for the total retained weight at physical position x and anchor a. Then u_{a,x}≤q'(x−a), the total mass b_a=Σ_x u_{a,x} at each anchor is ≤2, and Σ_a b_a=S. All positions lie in an interval of diameter ≤2H.

Sums over three option variables with a prescribed signed sum of physical positions, constrained to three distinct original anchors, have bounded total weight. Before convolution with the common error factors, an unsigned coefficient has at most six ordered representations in A. A mixed signed coefficient on distinct anchors has at most two: in a+b−c=a'+b'−c' compare the two ordinary triples, so the negative sites and then the two positive multisets agree. Reflect when necessary. Convolving with common error laws of mass ≤2 preserves an absolute bound, and restricting to U only reduces it. The unsigned three-site estimate also holds without anchor restrictions, including original repetitions. Similarly, pair sums with unit signs from two distinct anchors have bounded coefficients, since A is Sidon. A one-site coefficient is at most Σ_a q'(x−a)≤2. All estimates use nonnegative weights.

## Forcing six genuinely distinct endpoints in every large set of options

Build a simple six-uniform hypergraph whose edges are sets of vertices from six distinct anchors at six distinct physical positions which form two equal ordinary three-sums. The number of orderings and partitions per support is bounded by an absolute constant. Write E=e(U)/L⁶ for the scaled edge count induced on U.

Ignoring all coincidences, the sum of the weighted six-slot equality counts is at least c S⁶/H by Cauchy–Schwarz: a triple of total mass S³ takes only O(H) possible sum values. Bound the discarded configurations as follows.

- If two slots on the same side have the same anchor, their combined weights sum to at most Σ_a b_a²≤2S. Choose the third slot on that side with total mass S. The opposite unsigned triple weight at the resulting sum is bounded. This costs O(S²).
- Now each side uses three distinct anchors. When exactly one anchor occurs on both sides, first sum its two options, at cost O(S). The other four use distinct anchors; choose one freely, cost S, and bound the remaining signed triple. With exactly two shared anchors the two repeated pairs cost O(S²) and the remaining two distinct anchors have a bounded signed-difference coefficient at the prescribed displacement.
- If all three anchors are shared crosswise, specify five option positions. The remaining slot at its known anchor has one possible physical position, of weight ≤β+1/L. The other two repeated anchor pairs each cost O(S), and the anchor appearing only once among the five also costs S. This contributes O((β+1/L)S³).
- With six distinct anchors, discard a pair of equal physical positions. Summing the joint weight of two options at the same position with different anchors costs O(1) **over the whole line**: it is bounded by Σ_{d≠0} r_{A−A}(d)(q'*q̃')(d)≤4, since each nonzero signed native difference has multiplicity at most one. After this pair is specified, one of the other four slots is free and the remaining three have distinct anchors, costing O(S). This applies to equal positions in either orientation.

The cumulative bounds therefore give

    E ≥ c' S⁶/H − C(S²+S+(β+1/L)S³).

Whenever S is larger than a sufficiently large multiple of T, the first term dominates. In particular, with M a sufficiently large constant multiple of T and E₀=c₀M⁶/H for small enough constant c₀, every U with E≤E₀ has S≤M. Also whenever E≥E₀, then S≤C(HE)^{1/6}: if S≤M use E≥E₀, otherwise use the lower bound. The total input mass is O(H^{1/3}) by ordinary triple counting (and the bounded error-law mass).

## Container estimate and probability

We give the parameter calculation to specify the use of Saxton–Thomason Theorem 6.3. If the full hypergraph already has e/L⁶≤E₀, use the whole vertex set as one container of mass at most M. Otherwise apply that theorem at edge threshold L⁶E₀. For an induced U above threshold its average degree equals 6L⁵ E/S. Its maximum j-vertex codegree is at most C L⁴ S for j=2, and C L^{6−j} for 3≤j≤6. Indeed, after two slots are specified choose one remaining slot freely in U and use the bounded signed triple coefficient for distinct anchors. With ≥3 slots specified at most three variables remain. Distinct-anchor, sign and role possibilities contribute only fixed multiplicities. Incompatible specified vertices have degree zero.

Let

    ℓ=C₁ max{ S²/E, (S/E)^{1/5} },       τ(U)=ℓ/L.

For all sufficiently large H one has ℓ<1 at threshold and above: from S≤C(HE)^{1/6} the bounds are O(H/M⁴) and O(H^{1/5}/M), with M as chosen. Increasing C₁ above a universal constant makes each ratio Δ_j/(average_degree ×τ^{j−1}) sufficiently small. For j=2 this uses S²/E; for j=3 through 6 use ℓ<1 and ℓ⁵≥C S/E. These maximum degree ratios imply the averaged codegree hypothesis of the theorem. Also τ<1/2. Its logarithmic cost involving U is bounded by

    |U| τ log(1/τ) ≤ C log(2H) [ sqrt(H/E) + H^{1/5} ].

Indeed Sℓ≤C(S³/E+S^{6/5}/E^{1/5}) and substitute the bound on S. The log factor uses that L, the number of vertices, and all involved nonzero reciprocal parameters are polynomially bounded in H. Theorem 6.3 sums a supremum of this cost over geometric lower thresholds for E between E₀ and the full edge count. The first term sums geometrically; there are O(log H) terms for the second. Hence all independent sets lie in containers of mass at most M with

    log(number of containers) ≤ C[(H/M³)log(2H) + H^{1/5}log²(2H)].

The right side can be made at most a small fixed multiple of M for all large H, by the constant in M. Conditional on an actual error z at a, choose one of its Lq'(z) copies uniformly, independently across anchors. The probability of any individual copy is at most B₀/L. The number of selected vertices in a particular container is a sum of independent indicators, one per original anchor, with mean at most B₀M. Its tail at z≥B M is at most (eB₀M/z)^z. Union over the containers yields the claimed bounds.

A subrow of distinct output sites avoiding six-distinct collisions lifts to an independent set of selected vertices: take one actual representative anchor per output site. All six distinct physical sites necessarily use six distinct anchors. The bounds are summable over integer H, so they apply almost surely along any prescribed sequence with one donor per H, even without independence between different experiments.

## Consequences and scale sharpness

For uniform offsets, the second term is necessary up to constants. Start with a finite ordinary B₃ set in [1,floor(N/(5K))] of size ≫(N/K)^{1/3} when N/K is large (the finite Bose–Chowla construction suffices). Multiply its sites by 4K and translate into [1,N]. Any choice of offsets of magnitude at most K−1 in the stated one-sided interval keeps these sites B₃: distinct unperturbed triple sums differ by at least 4K and the perturbation of their difference has magnitude at most 3(K−1). The construction here asserts no matching lower bound for the first term.

There is a deterministic entropy consequence for **any** m labelled integer intervals of common length K inside [1,N]. Count assignments choosing one distinct site from each interval such that the resulting set is B₃. If none exists the count is zero. Otherwise take one successful assignment as the B₃ donor. Independent uniform choices in the same intervals are independent errors dominated by twice the common uniform probability on [−K+1,K−1]. The upper-tail estimate, or the more precise container bound before simplifying constants, gives for m≥B T

    number of ordinary B₃ assignments ≤ K^m exp(C M) (eB₀M/m)^m,
    M=C'[(N log(2N))^{1/4}+(N/K)^{1/3}].

Here require K≤N and use that all intervals lie in one ambient interval of diameter N. For m comparable to N^{1/3}, K→∞, and (N log(2N))^{1/4}≤(N/K)^{1/3}, the count is at most (C''K^{2/3})^m. Equivalently, joint laws on the m choices supported on valid assignments lose at least m(log K)/3−O(m) of entropy compared to independent uniform choices in that regime. Constants in the last comparison can depend on the cubic lower mass coefficient. This restricts the microscopic freedom of any dense finite B₃ description but cannot rule out a single highly correlated assignment.

Reference: D. Saxton and A. Thomason, *Hypergraph containers*, Invent. Math. 201 (2015), especially Theorem 6.3 for the induced edge-threshold summation. https://arxiv.org/abs/1204.6595
