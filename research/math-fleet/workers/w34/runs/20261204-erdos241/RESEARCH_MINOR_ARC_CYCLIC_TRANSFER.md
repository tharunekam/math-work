# Cyclic re-indexing of minor-arc phase profiles

Worker w34, Erdős 241. Write Λ=limsup f(N,3)³/N. Suppose N_j→∞, A_j⊆[1,N_j] are B3 sets, and m_j³/N_j→λ>0. Let θ_j be minor arcs in the following explicit sense:

    N_j ||kθ_j|| → ∞ for every fixed positive integer k.               (1)

Every limiting phase distribution ν of aθ_j modulo one, with a chosen uniformly from A_j, occurs (after any fixed circle cut) as an ordinary spatial profile of actual integer B3 sets in intervals of length (3+o(1))N_j. In particular every circle arc I satisfies

    ν(I)³ ≤ (3Λ/λ)|I|.                                                (2)

More generally if the joint spatial and phase measures converge weakly to ρ, for every interval J⊆[0,1] and every circle arc I,

    ρ(J×I)³ ≤ (3Λ/λ)|J| |I|.                                         (3)

For a globally maximizing sequence (λ=Λ), (2) bounds every minor-arc Fourier amplitude by 0.925430. The constant is exact for the elementary arc-occupation constraint used below; B3 realizability of an optimizer for this constraint is not asserted.

## A unit fraction with modulus immediately above 3N

There are integers P_j,b_j with gcd(b_j,P_j)=1 such that P_j>3N_j, P_j/N_j→3 and N_j||θ_j−b_j/P_j||→0. No distribution theorem about primes is needed.

By (1) and diagonalization choose integers K_j→∞ sufficiently slowly that N_j/K_j→∞ and min_(1≤k≤K_j²) N_j||kθ_j||>2K_j. Dirichlet's pigeonhole argument with Q=floor(N_j/K_j) gives some 1≤q≤Q and integer a with |qθ_j−a|≤1/Q≤2K_j/N_j, using a real lift. Reduce a/q. The reduced q still has that same error upper bound, so the minimum condition forces q>K_j². We therefore have q=o(N_j), q→∞ and N_j|θ_j−a/q|≤2K_j/q=o(1).

Since a and q are coprime there is P in (3N_j,3N_j+q] with aP≡1 mod q. Set b=(aP−1)/q. The determinant identity aP−bq=1 shows gcd(b,P)=1 and |b/P−a/q|=1/(qP). This gives all the claimed estimates.

## Real sets realizing the phase profile

Reduction modulo P>3N preserves B3 for A⊆[1,N]: congruent three-sums differ by less than P, hence are equal as integers. Multiplication by b modulo P and translation preserve this group property. Taking the least residue representatives and shifting the whole list into [1,P] gives m distinct integer B3 labels. The normalized positions differ on the circle by o(1) uniformly from the phases aθ_j, because a≤N_j. Every fixed rotation is realized by the choice of integer translation. If a cut lies in an atom of a preliminary limit, use the arc argument next before taking the cut; it will establish nonatomicity for every possible limit.

For any arc I, enlarge by a fixed small amount and rotate just before its start. The relabeled integer points lying in the enlarged window fit in at most (|I|+o(1)+enlargement)P consecutive positions. Their cardinality is bounded by f of that length. Portmanteau for open arcs, followed by decreasing the enlargement, gives (2). In particular the limit puts zero mass at every cut and the asserted spatial realization holds for all rotations. For (3), first restrict the original A_j to a slightly enlarged spatial interval J, translate it into [1,L_j], and absorb the translation's phase into the circle rotation. The same fraction construction applies since L_j/N_j→|J|>0 and (1) is unchanged by this fixed positive rescaling. The new modulus is (3|J|+o(1))N_j. Translation or rotation may depend on j because the length bound is uniform. Applying the same finite count and passing down through enlargements proves (3). Degenerate intervals follow by continuity from above.

For the Fourier bound, center the circle at an argument maximizing the real part of the first Fourier coefficient. If R is the circular distance of a random phase to that center, (2) gives P(R≤t)≤(6Λt/λ)^(1/3) for t≤1/2. The quantile of R at mass u is therefore at least λu³/(6Λ). Since cos(2πt) decreases on [0,1/2],

    |ν̂(1)| ≤ ∫_0^1 cos((πλ/(3Λ))u³) du.

At λ=Λ the integral is 0.9254292526309468… . Alternating Taylor bounds with terms (−1)^n(π/3)^(2n)/[(2n)!(6n+1)] certify the rounded upper bound. To see sharpness for (2) alone at λ=Λ, take a symmetric law supported in the circle arc [−1/6,1/6] with |X| quantile u³/6. The density decreases with distance from its center, so an arc of each length captures the most mass when centered there. This law attains both the centered arc inequality and the cosine integral. The stronger joint and signed-sum constraints on realizable profiles remain in force.
