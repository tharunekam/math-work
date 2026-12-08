# Sharp nonzero Fourier amplitude bound for the actual real derivatives

Every cubical derivative in the signed E138 problem is real-valued. This gives a complete local obstruction to a nonzero maximizing frequency which does not require any incidence model. Let p be an ODD prime and g:F_p→[−1,1] real. Write A=p⁻¹Σ_x|g(x)|, m=pA, r=⌊m⌋, t=m−r and z=exp(πi/p). For every nonzero frequency k,

    |ĝ(k)| ≤ p⁻¹ | (1+z+...+z^(r−1)) + t z^r |.

The empty sum is zero. This is the exact supremum over all real g of the given mass, for each fixed k. If m is integral the value is sin(mπ/(2p))/(p sin(π/(2p))). At full mass it is 1/(p sin(π/(2p))); in particular the usual unit-ball upper bound of 1 is unattainable at a nonzero frequency. The limit envelope is (2/π)sin(πA/2), with additive O(p⁻²) uniformly in A. Finite p and noninteger pA are included explicitly above.

## Finite proof

For the phase θ of the coefficient, its modulus is the average of g(x) times the real projection of e_p(−kx). Independently varying the allowed real sign at each site makes that projection at most |g(x)|·|cos(θ+2πkx/p)|. The p allowable directions, folded modulo π, are equally spaced by π/p because 2k permutes F_p. For each fixed θ the linear maximum at mass m and individual cap 1 fills r sites having the largest projections, and places t on a next site. This follows by moving mass from a smaller projection to a larger one. The largest projections are the nearest directions to zero in the circle of circumference π. After taking representatives in [−π/2,π/2], the chosen r full sites are consecutive and the fractional site is adjacent; a tie can be broken in this way. Thus their real projected sum is at most the modulus of the stated consecutive arc-vector sum, independent of where the arc starts or which endpoint bears the fractional weight. Conversely, take such a consecutive arc, choose each original real sign so its angular representative has the desired orientation, and use the prescribed full or fractional weights. The modulus of its actual sum is exactly the displayed value. The case m=p uses each folded direction once and has no fractional site.

For the uniform error estimate put u=π/(2p). The integer envelope sin(ru)/(p sin u) differs from (2/π)sin(ru) by O(p⁻²), uniformly in r≤p. The fractional vector is the affine interpolation of the two adjacent endpoint resultants. Their arguments differ by u, including the initial zero case by continuity. The difference between its chord norm and the linearly interpolated endpoint norms is ≤(1−cos u) times their larger norm after normalization, hence O(p⁻²). Linear interpolation of the twice-differentiable sine envelope also incurs O(p⁻²).

## A uniform algebraic threshold and the actual E138 consequence

If m≥8 and k≠0, the mass deficit satisfies

    A−|ĝ(k)| ≥ A³/32.

Indeed the folded arc of angular radius πA/4 around the maximizing line has at most pA/2+2≤3pA/4 sites. At least A/4 of the total normalized population weight therefore lies outside that arc. On it the projection loss is at least 1−cos(πA/4)≥A²/8. The proof uses only 0≤|g|≤1. If |g| is positive at two distinct sites, even without m≥8, equality |ĝ(k)|=A is impossible for k≠0: the corresponding folded directions are distinct in an odd prime field.

Thus every genuine derivative whose true marked modulus has deficit <A³/32 at mass at least 8/p has the actual zero frequency as its only possible such mark. All such directions already use the same physical polynomial identically zero, regardless of overlaps, sparsity of the domain, dimension, or tie-breaking. Conversely every nonzero-frequency obstruction in the signed E138 input exhibits an explicit local real phase-spread defect. The complex-valued common-path theorem at 618edd79 still applies to products or twists which are not real. These statements do not require that every large cube have a relatively saturated derivative.
