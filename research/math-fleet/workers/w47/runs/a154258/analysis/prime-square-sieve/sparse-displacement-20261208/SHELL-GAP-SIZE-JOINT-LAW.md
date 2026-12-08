# The input size and its nearest competing-shift scale have an explicit joint law

Use the notation and the pointwise separation lemma in TYPICAL-SHELL-POWER-GAPS.md, commit e5b5d4860ec874e984e611ac9d2822796950240d. Let G* be either directional gap, their minimum or their maximum. The finitely many offsets lacking a lower neighbor can be discarded in all distribution statements.

Uniformly for 0≤θ,η,ρ≤1, with H=log_α m,

    #{u in S_m : u≤m^η, G*(u)>m^θ}
      = (4/9) (max(η−θ,0))² H² + O(H),

    #{u in S_m : u≤m^η, G*(u)>u^ρ}
      = (4/9) η² (1−ρ) H² + O(H).

Thus for a uniformly selected DISTINCT original eligible offset, log u/log m has limiting distribution function η². Independently of that limiting variable, log G*/log u converges in distribution to the uniform law on [0,1]. Both properties hold along every sequence of integer roots tending to infinity. They hold on either parity after changing the coefficient from 4/9 to 2/9.

Indeed put a=i and b=2j. On the good pairs (all except O(H)) one has log_α u=max(a,b)+O(1) from the elementary growth of F_i and F_j², and log_α G*=min(a,b)+O(1) by the pointwise gap theorem. For the first assertion both exponents must lie in the interval [θH,ηH] up to constant-width boundary strips. Each strip contains O(H) lattice points, uniformly over the endpoints. The number in the core rectangle is (4/9)(max(η−θ,0))² H²+O(H), including the factor 1/2 from the doubled exponent b and the eligibility fraction 8/9.

For the second formula start with the square [0,ηH]² and impose min(a,b)>ρ max(a,b). This deletes two right triangles with combined area ρ η²H². Constant perturbations of the bounds change at most O(H) pairs: choose the larger exponent, and only O(1) choices of the smaller can lie within fixed distance of the line at ρ times that larger value. This estimate is uniform up to ρ=0 and ρ=1. Decompose into the fixed admissible classes of (i,j) modulo 3. Each such sublattice counts the polygon by area divided by its covolume up to O(H), uniformly because the polygon lies in an O(H)-sized square, has a bounded number of sides, and its boundary has O(H) length. Counting the retained 8 classes and the factor 1/2 gives the second formula.

For example at every large prime root, among distinct original offsets u≤sqrt(m), one half asymptotically need a shift change exceeding sqrt(u) to find even the first possible odd competitor. Across all offsets the proportion satisfying both conditions is 1/8, with absolute error O(1/log m). The two-sided no-competitor events have the direct original H2 meaning. No distribution theorem about primes is used.
