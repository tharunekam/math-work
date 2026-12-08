# Which characteristics can give one Ramsey graph small fitting rank?

Let G contain neither a k-clique nor an independent k-set and have at least 2^(k/3) vertices. Write r_p(G) for the minimum rank of an off-diagonal adjacency fit over any field of characteristic p. Each diagonal entry may be chosen independently. One graph, with its actual adjacencies, is fixed throughout. There is an absolute c>0 such that, for sufficiently large k and every integer 1≤s≤c k²,

    ∏_p p^[max(0,s−r_p(G))] ≤ (s+1)^((s+1)/2) / 2^s.

Each product is finite. In particular the same bound applies to a critical graph of order R(k,k)−1, by Erdős's first-moment lower bound. Its criticality is otherwise unnecessary.

## A disjoint common submatrix

Let q be the maximum real rank of any adjacency rectangle whose row and column vertex sets are disjoint. The Sudakov–Tomon monochromatic-rectangle theorem gives absolute C such that a Boolean matrix of real rank at most q contains a constant rectangle retaining a fraction at least 2^(−C sqrt(q)) of each side (increasing C for q≥1 if necessary). If q=0 the graph is empty and already contains an independent k-set.

Apply this theorem to an arbitrary balanced bipartition of the current vertex set. On each side retain the corresponding part of the constant rectangle. Each child has size at least one third of the parent times 2^(−C sqrt(q)), while all its edges to its sibling have the same color. Repeat for twelve levels. Choosing the absolute c small enough, q<c k² gives every leaf size at least 2^(k/8), for all sufficiently large k. The binomial Ramsey bound gives R(k,ceil(k/64))≤2^(k/8), so every leaf contains both a clique and an independent set of size ceil(k/64). For the numerical step put h=ceil(k/64); if h≥2, then the binomial upper estimate is at most (65^65 / 64^64)^(k/64) by the weighted binomial theorem with the two indices ≤k and k/64. The inequality 65^65<4·64^65 gives 65^65/64^64<256. The h=1 case is immediate.

The tree of 4,096 leaves is a cograph with monochromatic sibling joins. Its clique and independence numbers have product at least its number of leaves. At a red join add the red maxima and take the maximum of the blue ones, and interchange the roles at blue joins. At least 64 leaves therefore form a monochromatic complete configuration. Using the same color inside each of these leaves gives k vertices in one color, a contradiction. Consequently q≥c k². This proves a lower bound for a genuinely off-diagonal rectangle and also for every characteristic-zero fit. [Sudakov and Tomon, *Matrix discrepancy and the log-rank conjecture*](https://doi.org/10.1007/s10107-024-02117-9).

## A simultaneous determinant inequality

Choose a disjoint rectangle of rank q. For each s≤q it has a nonsingular s by s integer minor D. Every off-diagonal fitting matrix restricts to the same 0/1 entries on this rectangle. Extension of the prime field preserves the ranks of D by the minor criterion. Hence the prime-field rank of D modulo p is at most r_p(G), independently of the chosen fitted diagonal.

For an integer matrix D, if its rank modulo p is t, then p^(s−t) divides det D. To see this, permute t independent rows to the top, express each other row modulo p as a combination of them, lift the coefficients to integers, and subtract the corresponding integral row combinations. These row operations preserve the determinant up to sign, and the last s−t rows are divisible by p. This determinant valuation lemma is classical. Lee and Viola give a proof in Claim 3.3, citing R. M. Wilson's combinatorial analysis lecture notes, Theorem 1. [Lee and Viola, *Some Limitations of the Sum of Small-Bias Distributions*](https://theoryofcomputing.org/articles/v013a016/).

Distinct prime powers multiply, so the product in the theorem divides the nonzero integer |det D|. Border D by an initial row and column of ones and replace its interior by J−2D. Subtract the first row from each remaining row. The resulting determinant has absolute value 2^s |det D|. Its original rows all had norm sqrt(s+1), so Hadamard's inequality finishes the proof. In particular, any prime contributing a positive factor divides this single nonzero integer.

## Consequences for varying fields

Let u grow with k, with u=O(k), and write P_u for the product of all primes in which the fixed graph G admits a rank at most u fit. Take s=floor(u ln u), for large u. Since s≤c k² eventually,

    ln P_u ≤ [(s+1) ln(s+1)/2 − s ln 2] / (s−u)
           = (ln u + ln ln u + 1)/2 − ln 2 + o(1).

Thus P_u ≤ (sqrt(e)/2 + o(1)) sqrt(u ln u). The product includes the prime 2 whenever it qualifies. At most O(log u / log log u) distinct primes can qualify, by comparing their product with a factorial. In particular there can be at most one such prime exceeding (e/4 + o(1))^(1/4) (u ln u)^(1/4). This statement compares the fitting characteristics of the same graph. A separate family may choose different graphs at different k.

For every fixed odd p the [approximate-duality argument](https://github.com/tharunekam/math-work/pull/498) independently gives r_p(G)=Ω_p(k log k) for critical G. Consequently, an odd-characteristic sequence of critical fits with rank O(k) must have p→∞, while satisfying p=O(sqrt(k log k)). The binary case is covered separately by the product bound and does not satisfy the odd-prime approximate-duality hypothesis.

The same determinant gives a stronger lower bound for most characteristics. Take s=floor(c₁ k²) with 0<c₁<c. For any 0<δ<1, the primes with r_p(G)≤(1−δ)s satisfy

    Σ ln p ≤ [(s+1) ln(s+1)/2 − s ln 2] / (δs) = [ln k + O(1)]/δ.

Consequently, in any dyadic interval [x,2x] with x/log k tending to infinity, all but a proportion O(log k/(δx)) of its primes force fitting rank at least (1−δ)s. Here the conversion from weighted sums to a proportion uses the prime number theorem for the number of primes in [x,2x]. Taking δ=sqrt(log k/x) gives rank at least (1−o(1))s for a proportion 1−o(1) of the primes. This applies even to intervals just moderately above log k. The common-minor product estimate itself has no prime number theorem input.

There is also a lower estimate at every growing p. Put m=min(p,k), choose s=floor(c₁m²) with 0<c₁<min(c,1/4), and use the unbordered Hadamard bound |det D|≤s^(s/2). For m large, sqrt(s)≤m/2. Therefore

    r_p(G) ≥ s [1 − ln(s)/(2 ln p)] ≥ s ln 2 / ln m.

In particular r_p(G)=Ω(min(p,k)²/log(2+min(p,k))). Whenever p≥k^(1+ε) with fixed ε>0, choosing s=floor(c₁ k²) in the same formula gives r_p(G)=Ω_ε(k²). These statements locate obstructions for fields of growing characteristic and do not determine the limit of the diagonal Ramsey roots.

## Off-diagonal rank and deletion

Over any specified field let b be the largest rank of a disjoint row/column adjacency rectangle, commonly called the off-diagonal rank. Choose disjoint b-sets U,V such that P=A[U,V] is invertible. For any two distinct vertices x,y outside U∪V, the bordered (b+1)-minor with rows U,x and columns V,y is disjoint, hence singular. Its Schur complement gives A_xy=A[x,V] P⁻¹ A[U,y]. Consequently the induced graph outside these 2b vertices has an exact arbitrary-diagonal fit of rank at most b. When b=0 all off-diagonal entries vanish and the same conclusion follows with an empty pivot. This is the usual skeleton factorization on the entries determined by their maximal pivot. Off-diagonal rank and diagonal completion were studied by [Fiedler and Markham (1987)](https://doi.org/10.1016/0024-3795(87)90207-2).

For a critical k-avoider, the [near-critical gluing inequality](https://github.com/tharunekam/math-work/pull/494) on the remaining graph gives R(k−b−1,k−b)≤2b+1 whenever the two Ramsey parameters are positive. Taking t=k−b−1≥3, the first-moment bound R(t,t)>2^((t−1)/2) gives b>k−2−2 log₂(2b+1), and hence b>k−2−2 log₂(2k−1) whenever b<k. The smaller t cases satisfy the latter bound directly. Retaining the classical linear prefactor in R(t,t)≥c t 2^(t/2) gives b≥k−2 log₂k+2 log₂log₂k−O(1). The order bounds in this directory also apply to the remaining N−2b vertices. This supplies the corresponding pointwise and fixed-odd-characteristic asymptotics for the actual off-diagonal rank, including Ω_p(k log k) for every fixed odd characteristic.

## Exact finite computations

The companion integer program checks every square 0/1 matrix of orders one through four, 480 reproducible examples at orders five through 24, and the projective planes over F₂, F₃, F₅, F₇ and F₁₁. It computes each integer determinant by fraction-free Bareiss elimination, checks bordered Hadamard exactly, and for every nonsingular matrix verifies the joint divisibility for eight primes. Its 66,551 matrices include 23,140 nonsingular ones and 185,120 modular-rank checks. In the 133 by 133 incidence matrix of the order-11 plane the rank modulo 11 is 67, giving an actual 11^66 determinant divisor. The finite computations verify examples of the arithmetic argument. The clique-tree estimate, the passage to all k, and the combined characteristic theorem above are paper proofs.

The native verifier also targets four declarations in [RamseyDeterminantValuation.lean](RamseyDeterminantValuation.lean). Its statement `simultaneous_defects_dvd` uses the actual Mathlib ranks of reductions of the integer matrix and ranges over any finite set of prime characteristics.

[RamseyOffDiagonalPivot.lean](RamseyOffDiagonalPivot.lean) supplies an exact exterior completion from any maximum disjoint nonsingular pivot over a field, using Mathlib rank and determinant on the input matrix.
