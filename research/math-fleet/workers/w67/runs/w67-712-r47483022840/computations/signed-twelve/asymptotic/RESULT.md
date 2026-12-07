# A five-ninths asymptotic ceiling for the signed triple count

For a tetrahedron-free directed template write E for the number of ordinary triples and H for the number of absent triples with no outgoing fork. The signed count is E−H. The twelve-point census gives E−H≤124. Every signed triple survives n−2 deletions from an (n+1)-point template. Consequently the uniform ceiling starts at B₁₂=124 and satisfies Bₙ₊₁=⌊(n+1)Bₙ/(n−2)⌋.

The exact solution satisfies

    54 Bₙ = 5 n(n−1)(n−2) + 8n + c[n mod 9],

where c = (0,−8,−16,0,10,−16,0,−26,−16). The values at orders 12 through 18 are 124, 161, 204, 255, 313, 380 and 456. To prove the formula, write n=12+18t+r with 0≤r<18. Each residue gives an integer cubic Bₙ(t). Polynomial multiplication certifies (n+1)Bₙ=(n−2)Bₙ₊₁+R, where R and n−3−R both have nonnegative coefficients in t. At the end of a block the next polynomial is the first cubic evaluated at t+1. These identities prove the floor recurrence for every order.

In particular (E−H)/choose(n,3) has limsup at most 5/9. For any positive integer K, all n≥12+9K have signed density at most 5/9+1/(9K). The simpler finite upper bound differs from five ninths by at most (8n+10)/(54 choose(n,3)), of order n⁻². The argument permits H>E. The input from the twelve-point native census is recorded in the bound-124 and bound-124-131 directories. The arithmetic modules audit its consequences independently.

Any sequence of extremizers admitting orientations with H=o(n³) would now give the tetrahedron upper bound 5/9. Proving such a structural property for all extremizers remains open.
