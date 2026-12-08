# Spacing-dependent concentration and a finite description of all extremal steps

For the original eligible Fibonacci shift set S, for every a∈Z, d≥1 and L≥1, write H(a,d,L) for the number of h∈{0,…,L−1} with a+hd∈S. There is an absolute constant C with

    H(a,d,L) ≤ C [log(2L) + (log(2L))²/log(2d)].

In particular if d≥L^ε for fixed ε>0, each actual odd prime summand can account for O_ε(log(2L)) positions in *any* L-term progression. Any such progression all of whose inputs have original witnesses therefore needs Ω_ε(L/log(2L)) distinct genuine primes, independently of the base.

## An elementary local congruence bound, for every modulus including prime powers

Put w_0=(1,0), w_1=(0,1), w_(i+2)=w_(i+1)+w_i. Then F_(s+i)=w_i·(F_s,F_(s+1)), and consecutive Fibonacci values are coprime. Four distinct w_i cannot be collinear as real points. Indeed an invertible linear map sends them to (φ^i,ψ^i), where ψ=−1/φ. These points have distinct positive first coordinates, and lie on xy=1 or xy=−1. A vertical line contains at most one. For y=mx+b, m=0 gives at most one positive solution to each level. When m≠0, one of mx²+bx=±1 has product of roots negative, hence at most one positive root, and the other has at most two. Thus any line contains at most three points of the entire sequence.

Suppose four indices in a block of B consecutive indices have the same Fibonacci residue modulo d. At least one triangle of their coefficient vectors has a nonzero determinant Δ formed by differencing two sides. Both side differences annihilate (F_s,F_(s+1)) modulo d. Multiplication by the adjugate shows d divides both ΔF_s and ΔF_(s+1); by Bézout d divides Δ, also for composite d. On the other hand det(w_i,w_j)=(−1)^i F_(j−i) for i<j, by the recurrence or Cassini. Expanding the triangle determinant in three pair determinants gives 0<|Δ|≤3F_(B−1). Therefore **each residue occurs at most three times in any B consecutive Fibonacci indices whenever d>3F_(B−1)**. This obstruction does not use prime factorization or period bounds.

## Applying the bound at the progression's own spacing

Use the near/far decomposition in theorem.md. In the near case, where a≤Ld, both large coordinates have at most M=O(log(2L)) ordinary and N=O(log(2L)) squared indices. For each t the ordinary F_s must be congruent to a−F_t² mod d. For large d choose B comparable to log(2d) with 3F_(B−1)<d, for instance B=floor(log_φ(d/4))+1 when d≥4. The M ordinary indices form an interval, so there are at most 3ceil(M/B) possible s for that t. This gives O(log(2L)+log²(2L)/log(2d)). One or both small coordinates and the far case already contribute O(log(2L)) uniformly. Bounded d are handled by theorem.md. The result remains valid for the larger shift set without the parity condition.

## Extremal steps for any prescribed nonempty family

Let D be any nonempty set of positive steps. For fixed d put T_d=lcm(3,PisanoPeriod(d)), using period one for d=1. For each residue a mod d, let m_d(a) count the pairs (i,j) mod T_d with at least one of i,j nonzero modulo three and F_i+F_j²≡a mod d. Define

    c_d = max_a m_d(a)/(2 T_d²).

Then the supremum of H over steps in D and over all integer starts satisfies

    max_(d∈D,a) H(a,d,L) = [max_(d∈D) c_d] (log_φ L)² + O_D(log(2L)).

The maximum of the c_d is positive and attained on a **finite** set. For all sufficiently large L, every step actually maximizing occupancy belongs to that finite maximizer set. This applies equally to the largest number of positions explainable by one genuine prime, by translation.

For fixed d, periodic counting of index pairs in the near rectangle and the O(log L) far bound give c_d as an upper coefficient. For its lower coefficient choose bounded a in a maximizing residue, and allow each summand up to dL/4. The number of index pairs in each residue class differs from the main term by O_d(log L). The whole unrestricted collision classification incurs just O_d(log L) duplicate sums. This gives the fixed-step equality with linear logarithmic error. The preceding uniform bound implies c_d≪1/log(2d). Choose some d₀∈D with c_(d₀)>0. The uniform estimate rules out every sufficiently large d in D by a fixed positive coefficient gap for all sufficiently large L. On the remaining finite set, periodic counting and the positive gap between the largest coefficient and all smaller coefficients give both assertions.
