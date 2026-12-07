# Exact joint and whole-column coverage on the 720 stripe

The 260 affine characters in `stripe-720-density.json` specify one CRT progression of multipliers, each congruent to 1 modulo 6. For the exponent pairs `(k,l) = (k,720t)`, the listed divisors cover exactly **2311103055421491384323/2311105969453881600000** of the pairs `(k,t)`, or **99.99987391177953%**. Exactly **391242155663/391533912000** of the horizontal exponents `k` are covered for **every** nonnegative `t`, or **99.92548376320465%**. These are finite-period natural densities. An unlisted prime could also divide a term.

The progression has a 963-digit representative and a 964-digit modulus. The 131 rows of the earlier mixed-column construction were kept fixed, then 129 compatible unused moduli from a hierarchical search were added. Every listed factor is greater than one and smaller than every term throughout this progression.

## Exact counting

The independently executable base proof `stripe_720_4312.py` covers every column outside eight classes modulo 4320. For each exceptional `k₀` and each of six possible `l₀`, write `k = k₀ + 4320u` and `l = l₀ + 4320v`. Restricting a row `a k + b l = c mod e` gives a linear congruence in `(u,v)`. If its right-hand side is incompatible with the gcd of its coefficients and modulus, that row vanishes on the entire cell. Otherwise division by the gcd gives a primitive character with a smaller modulus.

The Chinese remainder theorem separates all local moduli into independent prime-power coordinates. For the joint density, a bit mask records which row congruences still hold after the coordinates processed so far. Each next coordinate intersects this mask with the mask for that local choice. An assignment is already covered as soon as a surviving row has had its entire modulus processed. Counting the other assignments by equal masks gives the exact joint density using bounded integer counters.

For whole horizontal columns the quantifiers differ. Given `u`, a column fails precisely when **some** vertical residue or some `v` evades every row. The checker keeps *sets* of candidate masks for the vertical choices; a smaller mask can replace any of its supersets because later coordinates only remove bits. Vertical residues belonging to different coarse cells have disjoint row identifiers. Their alternatives are tracked jointly to avoid counting the same horizontal exponent twice.

Run `python3 stripe_720_density.py` beside the existing base certificate. Its inputs are exact integers. The output also checks the particular surviving pair `(21579,8640)`. At this pair, writing `a = 2^21579 · 3^8640`, the CRT representative and modulus satisfy `gcd(1+a m,a A)=1`. Dirichlet's theorem then supplies infinitely many multipliers in this explicit progression for which that term is prime. The 260-phase construction therefore does not give a uniform complete 720-stripe theorem.
