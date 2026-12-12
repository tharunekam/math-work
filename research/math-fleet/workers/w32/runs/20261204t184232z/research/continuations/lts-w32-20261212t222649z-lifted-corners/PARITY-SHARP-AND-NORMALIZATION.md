# Parity-sharp lifted-corner bound; structured multiblock construction

## Sharp actual spacing including parity

For equal integer squared norms N(a-b)=N(a-b'), N(b-b') is even: reduce the polarization identity modulo 2. All selected primes are odd. The quotient in the preceding lifted-corner theorem is odd, so
  2 M E^2 / D(b,b')^3 | N(b-b').
Consequently D^3 >= M E^2/(2 R^2), and same-tag squared separation is at least 2 M E^2. The previous disk packing bound can use sqrt(2 M E^2) in place of sqrt(M E^2). This is an actual collision restriction, not a count of candidate tags.

The factor 2 and all prime exponents are simultaneously sharp. Let E be any product of positive powers of distinct odd split primes, choose a Gaussian integer g with N(g)=E containing just one orientation at every selected prime, and let
  z = 1+i(E-1), z' = 1-E-i,
  b=g z, b'=g z', c=conjugate(g).
Then N(z)=N(z') and N(z-z')=2E^2. Also z,z' congruent modulo E, with norm congruent to 2 modulo every selected prime. Thus b and b' occupy the same lifted corner, while c occupies its opposite complementary corner. The masks
  A={0,b+c,E}, B={b,b',c}
are balanced, disjoint and have the required two nondegenerate corners at every selected prime. Disjointness across colors follows already from the four distinct opposite local residues. The two A points 0,E are distinct, b+c is in the other corner, and b,b' distinct. All cross norms are divisible by E. The pin 0 has the actual equality N(b)=N(b'), with N(b-b')=2E^3. Multiplying every point by a Gaussian integer lambda of norm C with chosen local exponents r,s, supported at the selected primes, gives M=C E, h as above, and exact N(lambda(b-b'))=2ME^2. This exhausts the divisibility and parity budget. These sharp witnesses do not have small physical radii; they are not asymptotic solutions.

## Noncollinear balanced construction with separated prime-power blocks

Take t>=3 distinct split primes p_j, choose primitive Gaussian representatives (a_j,b_j) of p_j^2, and set m_j=p_j^2, M=product m_j, w_j=M/m_j. At each j use two perpendicular integer vectors U_j=(a_j,0), V_j=(0,b_j), optionally quarter-turning both together. Both a_j,b_j are nonzero and coprime to each other and to p_j. Define
  A={sum_j eps_j w_j U_j : eps in {-1,1}^t},
  B={sum_j eta_j w_j V_j : eta in {-1,1}^t}.
If both orientations are used, both colors are noncollinear. Modulo each m_j all other terms vanish. Since a_j^2+b_j^2=m_j, the split-coordinate residues at j are two opposite corners in A and their complementary corners in B, with unit gaps. Thus every mixed squared norm is divisible by M. Distinct sign words are distinguished at their first differing prime; the two colors have disjoint local residues. Each color has exactly n=2^t actual points. The physical radius satisfies R/M <= sum_j 1/p_j.

The construction admits arbitrarily separated macroblocks with weighted prime mass tending to infinity and R/M tending to zero. Use the classical divergence of sum_{p=1 mod 4} 1/p (also follows from the Euler products for zeta and the nonzero finite L(1,chi_4)). Choose successive finite prime blocks indexed j with reciprocal mass between 2^(-j-2) and 2^(-j-1), all primes sufficiently large that log p>=2^(j+2), and exceeding any prescribed gap from the prior block. The block weighted mass is at least 1; to stay below the reciprocal upper cap, start beyond a point where each term is smaller than the lower cap and stop when that cap is reached. Take the finite union of blocks j through 2j. Its reciprocal mass tends to zero, its log-weighted mass grows at least j+1, and both orientation groups may be used. This gives a genuine sparse, balanced, two-dimensional construction, not an upper envelope for nonexistent points. It is not a claim of root-scale compression.

The actual edge set is invariant under independent global sign changes of the two Cartesian coordinates: flip the relevant eps or eta sign for each prime. This action has four edges per orbit, so K<=n^2/4. Distinct orbits may share a distance; equality with n^2/4 is observed in the seven finite alternating cases, not asserted in general. The full axial masks are collinear and satisfy K>=n/2. Every pin in all seven finite alternating masks is injective. The finite random-lift and random masks likewise give no evidence of macroscopic compression. No root-scale upper bound has been obtained for these two-dimensional masks.

## Exact similarity normalization of the structured construction

The Gaussian gcd of all point differences divides 2 up to a unit. Indeed, same-color sign flips include the vectors 2 w_j U_j and 2 w_j V_j for every j. Multiplying by units and using gcd(a_j,b_j)=1, any common Gaussian divisor must divide 2 w_j for each j; gcd_j w_j=1. In particular no selected odd prime can be removed as a common Gaussian factor.

There is also an exact formula for the gcd of the complete *actual* squared-distance palette when t>=3. Set c_j,d_j to the absolute horizontal and vertical components of the local displacement (possibly interchanged by the quarter turn). The full edges range over independent signs sigma_j,tau_j in
  X=sum sigma_j w_j c_j, Y=sum tau_j w_j d_j.
All labels L=(X^2+Y^2)/M are integers. The gcd g0 of these labels divides every double sign difference, so for i!=j it divides
  8 M/(m_i m_j) c_i c_j
and the analogous expression with d_i d_j. This follows by evaluating all four choices of the two signs and taking their alternating sum.

For an odd prime ell outside the selected primes, if ell|g0, at most one c_j and at most one d_j can be units modulo ell. But for every j at least one is a unit (their gcd is 1); t>=3 gives a contradiction. For a selected p_i, if p_i|g0, the double differences with i and any j!=i force both c_j and d_j divisible by p_i, also impossible. Thus g0 is a power of 2.

Since c_j,d_j are of opposite parity, if t is odd the squared norm is odd and g0=1. If t is even and the counts of odd c_j and odd d_j are both odd, X,Y are both odd, so g0=2. Otherwise both counts are even and X,Y are even; changing one sign of an odd term toggles its coordinate modulo 4 without changing the other. There exists an actual edge with exactly one coordinate 2 modulo 4 and the other 0 modulo 4, hence N=4 modulo 8 and g0=4. The common Gaussian gcd has norm exactly 1,2,4 in these respective cases: all within-color differences are even, and the cross-edge parity rules decide whether the common divisor is a unit, 1+i, or 2. Consequently after dividing out the common Gaussian gcd the complete squared-distance spectrum has gcd exactly M. This common arithmetic erasure is not an inactive geometric similarity factor. The physical radius bound remains valid after normalization.

## Independent computational and mathematical review

- JS actual enumeration: 33 balanced disjoint configurations, 611677 complete cross edges, 87385 actual equal-label unordered target-pair certificates across both pin colors, 35900 tag checks. 28 are subperiod; 5 sharp stress examples are intentionally not. Exhaustive local ring enumeration covers 11977 valid ordered nonempty mask pairs for (p,k)=(2,1),(3,1),(2,2), of which 700 are nondegenerate exceptional cases, 2873 regular cases, 8404 degenerate cases. The local classification (not the Gaussian argument) also applies to p=2.
- Independent Python Cartesian reconstruction and iterative CRT: all 33 original rows agree in n, attained K, maximum fiber, minimum pin diversity, collision pairs, same-tag collision pairs and subperiod flag (231 common fields excluding labels for row kind). All 611677 complete cross edges and 87385 actual collision certificates replayed, now checking the improved odd-modulus parity divisor. Five new parity-sharp configurations add 45 complete mixed edges and five actual same-tag collision certificates; all have n=3 and K=6.
- The initial Python replay had reversed the tag index on the two pin colors; its sharp same-tag count disagreed with JS, so it was rejected and repaired before the final replay. Both final Python and result files match exact executed Git blobs. Two missing blank lines in initial staging were repaired before advancing w32. The checks are independent algorithms by the same worker, not external review.
- The proof of exact palette gcd above agrees with all twelve tested structured cases of t>=3. It uses double differences of actual attained labels, not congruence-envelope counting.
- The worker chose the prime lists, prime powers, alternating orientations and pseudo-random gap controls. Controls are not norm-matched to all endpoint radii, and no improvement over an optimal lattice is asserted. The finite case with n=256 has K=16384 alternating versus 32768 random. The larger n=512 random-lift example has K=114688 and every pin injective. The asymptotic construction proves growing weighted mass and subperiod radius but only a quadratic palette upper bound.
- Complete local inverse proof, p-adic transfer, parity sharpness and normalization are ordinary mathematical proofs. The staged Lean algebra interfaces are not yet compiled. Local lean/lake/elan unavailable and git direct DNS failed. Preserve the live foreground owner's checker responsibility. Do not mark any result as official root acceptance or publication-ready.
