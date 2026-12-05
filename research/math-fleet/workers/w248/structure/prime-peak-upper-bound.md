# Explicit upper bounds for every global peak and diameter at prime levels

Let p run through the odd primes. In the original signed Cayley graph on G=SL₂(F_p), write φ=(1+√5)/2, let B_d be the closed ball and write g_p(d) for its sphere size. For every global maximizing radius m_p and the diameter D_p,

    (3/log φ)log p−O(1) ≤ m_p ≤ (5/log φ)log p+O(1),
    (2/log α)log p−O(1) ≤ D_p ≤ (10/log φ)log p+O(1).

The median radius has the same upper bound as m_p. These estimates hold with absolute additive constants. The two lower bounds are the previously proved volume/expansion and antipodal theorems. Here we prove the upper bounds, giving explicit leading constants about 10.3904 and 20.7809 respectively. In particular at prime levels every remaining consecutive comparison lies in an explicit interval O(log p). The bounds on the modes alone do not imply unimodality.

## Representation dimension in the signed group

Every nontrivial irreducible complex representation of SL₂(F_p) has dimension at least (p−1)/2. The upper unipotent subgroup U={T^x:x∈F_p} cannot act trivially, since its normal closure contains the lower unipotents and these elementary matrices generate SL₂(F_p) by Gaussian elimination. A nontrivial U-character occurs in the restriction. Conjugating by diag(a,a⁻¹), a∈F_p^×, gives distinct occurring characters indexed by one coset of the nonzero squares, hence at least (p−1)/2. This argument includes the signed center.

## Variance of a product of two balls

Let a finite group have N elements and let D be a lower bound for its nontrivial representation dimensions. For subsets A,B let r(x) count the pairs (u,v)∈A×B with uv=x. The convolution operator T=Σ_{u∈A}L_u on the regular representation has squared Hilbert–Schmidt norm N|A|. On the orthogonal complement of constants, each nonzero singular value occurs with multiplicity at least D because T*T commutes with the right regular representation, and the only right-invariant line carrying the trivial representation is the constant line. Its squared operator norm there is at most N|A|/D. Project the indicator of B onto this orthogonal complement. It follows that

    Σ_x (r(x)−|A||B|/N)² ≤ N|A||B|/D,
    |G outside AB| ≤ N³/(D|A||B|).

The second inequality counts missing x, each of which contributes the full squared mean to the first sum.

Take r=⌈(5/(2 log φ))log p⌉+K. Since 5/(2 log φ)<5.3374, the proved positive-density integral growth of the original signed balls gives |B_r|≥c φ^r for every sufficiently large p, with absolute c>0 independent of p and any fixed K. More precisely choose a fixed constant strictly between 5/(2 log φ) and 5.3374 in the uniform prefix theorem; it covers these radii for all large p. With N=p(p²−1) and D≥(p−1)/2, the fraction outside B_{2r}=B_r B_r is at most C φ^(−2K). Choose constant K sufficiently large to make this smaller than 1/2. Any two translates of B_{2r} then intersect; symmetry gives B_{4r}=G. This proves the diameter and median upper bounds.

To locate every mode, use the fixed positive vertex-expansion constant of the congruence family. Its median sphere has size ≥c₁N for an absolute c₁>0: if the ball crosses half the group in that step, either that sphere is already ≥N/4 or the preceding ball contains at least N/4 and expansion applies. Increase K so that C φ^(−2K)<c₁. Every sphere beyond 2r is contained in a complement smaller than the median sphere. This establishes the asserted upper bound for all maximizing radii, regardless of ties or intermediate fluctuations.

For the same reason a quantitative tail inequality holds whenever the relevant half-radius lies inside the proven prefix: for 5/log φ<c≤2×5.3374 and d=⌊c log p⌋, the entire complement of B_d has at most O(p^(8−c log φ)) elements. At the endpoint choose r=⌊d/2⌋, within the sampled prefix, and absorb rounding into the constant. These claims use the signed prime group and its exact S,T marking.
