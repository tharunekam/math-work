# Conditional local limits for long integer linear forms

Worker w34, Erdős 241, 2026-12-04. Written interval result, not a Lean receipt. This is a consequence of the moving-frequency fourth-energy inequality in RESEARCH_SEPARATED_FOURIER_PROFILES.md and the exact integral B3 sixth moment. It neither constructs an extremizer nor improves the unconditional upper density coefficient.

## Local limit, including the lattice point

Let A_j⊆[1,N_j] be B3, m_j=|A_j|→∞, m_j³/N_j→λ>0. Write F_j(θ)=Σ_{a∈A_j}exp(2πiaθ). Assume the following scale-sensitive Fourier uniformity:

    lim_{R→∞} limsup_j sup_{N_j||θ||≥R} |F_j(θ)|/m_j = 0.          (1)

At the old scalar threshold λ=2/c_* this is proved in the separated-profile note. The result below applies at any positive λ where (1) is known. Pass to a subsequence with ordinary empirical probability measures on A_j/N_j converging weakly to μ. The earlier energy bound gives ∫|μ̂(z)|⁴dz≤2/λ, with μ̂(z)=∫exp(−2πizx)dμ(x).

Fix s≥7 and nonzero integers c₁,...,c_s with greatest common divisor one. For each integer t let R_j(t) count all *ordered* solutions in A_j^s of Σ_i c_i a_i=t. Write D_c μ for pushforward by x↦cx, and ρ for the density of D_{c₁}μ*...*D_{c_s}μ. Then ρ is continuous and

    sup_{t∈ℤ} | (N_j/m_j^s) R_j(t) − ρ(t/N_j) | → 0.                (2)

This is uniform even if t is selected from the exceptional difference set of A_j. It is a conclusion about a *single integer* per fiber, not just an average over a window. The density depends on the chosen subsequential spatial limit. For coefficients with positive gcd d>1, divide them and t by d on the sublattice dℤ and use the reduced convolution density at t/(dN_j). Equivalently the on-sublattice main term for (N_j/m_j^s)R_j(t) is d times the original density at t/N_j. Off that sublattice R_j is zero.

## Proof

The characteristic function of the indicated convolution is the product of the s rescaled characteristic functions μ̂(c_i z). It is integrable: any four factors lie in L⁴ by the scalar bound and change of variables, the rest have supremum at most one, and Hölder applies. Fourier inversion therefore supplies the continuous density ρ.

The key discrete input is

    ∫_T |F_j|⁶ = 6m_j³−9m_j²+4m_j ≤ 6m_j³.                            (3)

B3 makes two equal three-sums have identical multisets; counting the three possible multiplicity patterns gives the identity. Haar probability on the circle is invariant under θ↦cθ for any nonzero integer c, including negative values.

Choose integers v_i with Σ_i v_i c_i=1 and put B=Σ_i |v_i|≥1. By the triangle inequality on the circle,

    ||θ|| ≤ B max_i ||c_i θ||.

If N_j||θ||≥R, at least one factor |F_j(c_i θ)|/m_j is at most δ_j(R/B), where δ_j(u)=sup_{N_j||α||≥u}|F_j(α)|/m_j. Remove one such small factor, bound any s−7 other factors by m_j, and integrate the remaining six by Hölder and (3). To account for the varying choice of the small factor, sum over at most s possibilities. It follows that

    ∫_{N_j||θ||≥R} ∏_i |F_j(c_i θ)| dθ ≤ 6s δ_j(R/B) m_j^{s−3}.       (4)

No cancellation or unproved independence is used. In particular, near a rational with small denominator some individual factors might have principal-scale size. The Bézout step requires only one small factor and handles these arcs too.

On the principal arc θ=z/N_j, |z|≤R, weak convergence gives F_j(c_i z/N_j)/m_j→μ̂(−c_i z). The products are bounded by one, so dominated convergence on [−R,R] gives L¹ convergence. After Fourier inversion of the lattice count, multiplication by exp(−2πitz/N_j) has modulus one. Thus the principal-arc approximation error is uniform in t. The inverse Fourier integral for ρ has an L¹ tail tending to zero. Multiply (4) by N_j/m_j^s, first take limsup in j and then R→∞, and use (1): this proves (2).

## Removing repeated entries and extracting disjoint solutions

The same limit holds if every coordinate must be distinct. For a specified pair a_i=a_k with c_i+c_k nonzero, merge these coordinates. The resulting s−1≥6 nonzero factors have absolute integral ≤6m_j^{s−4}, by (3), Hölder for six factors and the supremum bound for the rest. If c_i+c_k=0, the common value has m_j choices. For s≥8 the remaining s−2≥6 factors give the same total bound 6m_j^{s−4}. When s=7, the remaining five factors instead have absolute integral ≤(6m_j³)^{5/6} by Hölder on the probability circle; multiplying by m_j gives O(m_j^{7/2})=o(m_j⁴). The finite union over pairs is negligible at the scale m_j^{s−3}. This argument is uniform in t and does not require (1).

There is a further combinatorial consequence on lattice targets t_j with t_j/N_j→u and ρ(u)>0. There are (λρ(u)+o(1))m_j^{s−3} distinct-coordinate ordered solutions. For a given label in a given position, fixing it leaves s−1≥6 variables, giving at most 6m_j^{s−4} solutions by (3), independently of the target. Greedily selecting one ordered solution and deleting all solutions containing any of its s labels therefore removes at most 6s²m_j^{s−4} solutions at each step. For large j there is a family of at least (λρ(u)/(12s²))m_j solutions with pairwise disjoint label sets. This is conditional on (1) and the positive density value ρ(u), and is not an assertion about equations with six or fewer variables.

## What the result does not establish

At degree six the known uniform sixth-moment bound leaves no extra small factor in (4). In particular this proof does not predict E6 at arbitrary integer shifts, disallow B3 sets at the scalar threshold, or imply the coefficient-one root theorem. To obtain a contradiction one would need an arithmetic configuration forced by such a local limit but incompatible with B3 or with another rigorous property of the same sequence. None is assumed here.
