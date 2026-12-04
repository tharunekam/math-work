# A single periodic interval for a prescribed finite list of rational dilations

For A={2^{-2^n}:n≥0}, every finite set T of nonzero rational dilations and every ε>0 admit a single periodic hole of normalized width less than ε that hits every translate of tA simultaneously for all t in some open neighborhood of T. The period and the neighborhood depend on T and ε. This contrasts mathematically with the full-octave obstruction in PeriodicObstruction.md, which requires at least a half-period for one arc.

Take a common denominator D>0 so c_s=D s is a nonzero integer for every s in T. Choose a prime k greater than all |c_s| and sufficiently large that 1/k<ε. Let H be a positive integer and write η=2^{-H}. Use k source indices n_j increasing consecutively, j=0,...,k−1, starting so high that the exponent e_j=2^{n_j} satisfies e_0≥H. The H-bit ranges ending just below e_j do not overlap. The integer

    α = Σ_j floor(2^H j/k) · 2^{e_j-H}

has fractional part {α 2^{-e_j}} within η of j/k for each j: the designated bit range supplies the truncated fraction, lower bits contribute less than η, and higher bits contribute integers. The frequency λ=Dα is positive for H sufficiently large. At center s the normalized sample points λ s 2^{-e_j} modulo one lie within |c_s|η of all k equally spaced grid points, since multiplication by c_s permutes residues modulo k. Any circular arc of length greater than 1/k+2|c_s|η must meet those sample points. This statement also applies after any common translation of all sample points.

If |t−s| < η/(λ·2^{-e_0}), every sampled circle coordinate moves by at most η. Thus one closed arc of normalized width 1/k+2(max_s|c_s|+1)η suffices throughout all these scale windows, for every real translation. Concretely, take the periodic inverse image of that arc under y↦λ y modulo one. Choose H large enough for this width to be < ε. Compactness of the circle, or the circular maximum-gap criterion, includes the endpoints of the closed arc.

The exact certificate uses k=7, H=10, D=2 and centers {1/2,1,3/2,2,−1}. One interval of fractional width 547/3584 per period (about 15.26%) hits all translates throughout all five certified neighborhoods. The JSON records the exact frequency, slope radius and maximum gap at each center. Its period is extremely small and its slope neighborhoods correspondingly narrow. No covering assertion for all slopes between the centers follows. Reproduce with `python3 resonant_blocker.py`.
