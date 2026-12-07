# An explicit fifth-power bound for the Jacobsthal covering length

The source proves the candidate inequality `Erdos687.Y x ≤ 2^18*x^5` above `2^1048576`. For every integer `x ≥ 2` the candidate gives `Y(x) ≤ 2^1048594 x^5`. The joint fourth- and fifth-power kernel replay audits 243 named declarations in 84 modules. As of this checkpoint, the original kernel verdict is pending.

## Prime counting and density

Vandermonde's identity gives C(192m,32m) ≥ C(192,32)^m. The integer C(192,32) is 2861517736436550142707282052072092546 and satisfies 2^640 3^480 ≤ C(192,32) 2^1280. Applying the preceding five-factor factorial inequality at 960m bounds ψ(960m)−ψ(160m) by 1280m log 2 ≤ 888m. Monotonicity and strong induction at the next multiple of 960 give θ(t) ≤ (10/9)t + 2000000². A finite Abel sum then bounds the prime reciprocal mass of each sufficiently large doubled logarithmic shell by 193/250.

Each dyadic shell has surviving Euler product at least 1/81. Multiplying the truncated disjoint shell products, including the factor 1/2 for the prime 2, gives a lower bound of 1/(2·128^m) at the mth double-exponential cutoff. For x ≥ 2^2048 this yields x q(x)^16 ≥ 1 for the prime survival density q(x).

## Six terminal regimes

Take B = 2^(2^m) to be the canonical upper dyadic cutoff and set u = log B/log(2x). Use successive upper endpoints 5/4, 3/2, 43/25, 183/100, 39/20 and 2, with equality assigned to the earlier regime. The first four regimes use rank zero on the outer block, followed by respectively one, two, three or four rank-two blocks. The last two use rank zero on the first two blocks, then respectively zero or one rank-two blocks. Up to index 9 the remaining blocks have rank four. Larger indices use the established factorial orders.

For every regime, the exact rational sum of the relative errors lies below 511/512. Clearing the power of the endpoint scale in the six CRT bounds gives exponents 7331, 3669, 47053, 189009, 37905 and 1550. The corresponding limits from the density estimate are 7584, 3792, 47400, 189600, 37920 and 1896. The fifth regime has the smallest margin, 15. Thus the signed survivor count is positive at H = 2^18 x^5. The prior sixth-power estimate covers the finite initial range.

The integer and rational witnesses are independently reproduced by `check-fifth.mjs`.
