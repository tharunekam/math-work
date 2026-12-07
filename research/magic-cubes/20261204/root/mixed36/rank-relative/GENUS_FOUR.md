# Three genus-four curves from the simultaneous descent

Let D=721, E=35929, F=35208, N=DEF. Every positive rational completion of this strip has Vandermonde M=M₀t³, with M₀ one of 5208, 342, N/27. The discriminant obtained in REVIEW.md equals S²=3M(4N−M³). Setting v=1/t and W=S/M² gives a rational point on the corresponding smooth genus-four curve

    W² + 3 = (12N/M₀³)v⁹.

For either old column v=1 using the representative matching its actual M. The infinity cover still permits unknown finite points. Testing only the positive rational v recovers all possible positive completions after the earlier slope and cube-scaling tests.

For all three curves the degree-three quotient with coordinates U=(12N/M₀)v³ and V=12N W is V²=U³−432N². This is exactly the elliptic factor certified to have rational rank at least two in quotient_rank.py. The remaining dimension-three abelian factor comes from the primitive order-nine characters of v→ζ₉v. The differentials of the genus-four curve have characters 1,2,3,4; character 3 gives the elliptic quotient and 1,2,4 and their conjugates give the threefold. No rank of this residual factor or exhaustive rational-point determination is certified here.

A direct two-descent on the odd-degree hyperelliptic model involves the degree-nine field obtained by adjoining a ninth root of M₀³/(4N). For each p=7,19,31,61,103,163 its valuation is either −1 or 2, hence coprime to nine. At each such p a ninth root has valuation with denominator nine, proving irreducibility and total tame ramification. The discriminant of each number field is thus divisible by (7·19·31·61·103·163)⁸. This explains the size of this particular class/group computation; it does not exclude other descent strategies. The gap curves arising from the integral numerator differences have one known nonflex (1:1:1). A direct tangent formula on A X³+C Z³=(A+C)Y³ yields the distinct rational point (X,Z,Y)=(A+2C,−2A−C,A−C). Thus a simple rational rank-zero argument would also require nontrivial torsion on that diagonal cubic's Jacobian. For the two finite cases with cubefree twist coefficients 651 and 342 the Jacobian has trivial rational torsion.
