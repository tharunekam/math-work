# Physical old spokes on the cosine grid

Write θ(t,j)=2πj/t and ζ=exp(2πi/t). For the physical polygon chart(c+a·ζʲ), the normalized observer is w=(chart⁻¹(x)−c)/a, its radius is β=|w| and its polar angle is γ=arg(w). Every old physical spoke at residue j gives an exponent 1≤e≤⌊t/2⌋ satisfying

    cos(2πe/t) = (1−β²)/2 + β cos(2πj/t−γ).

The proof reads an old chord as the norm of a nonidentity quotient of two polygon roots. Write that quotient as a power ζᵏ, 0<k<t, and cancel the physical similarity scale from the equality of the two distances. Squaring the chord gives 2−2cos(2πk/t). Squaring the spoke gives β²+1−2βcos(2πj/t−γ). If k exceeds t/2, replace it by t−k, which has the same cosine. The public helpers theta_half and theta_strict give the interval (0,π] for the old angle and strict monotonicity of the angular parametrization on Fin t.

The theorem recovered_grid starts with the genuine ambient points and a noncentral off-circle observer, constructs the regular polygon, and proves that β is nonzero and differs from one. It gives at least ⌊t/2⌋ distinct residues j satisfying the displayed equation. The lower bound counts a residue once even if multiple equalities are supplied there.

A separately implemented exact check compares the squared-distance and folded-cosine kernels in Z[ζ] for all polygon orders from 3 through 65, observer radii b/a with 1≤a≤5 and 1≤b≤9 distinct, and all rotations by polygon phases. It checked 1,851,440 angular comparisons and 7,122 actual old-spoke hits over 85,680 observer cases, including repeated presentations of equal rational radii. Every match and its precise half-grid exponent agreed.
