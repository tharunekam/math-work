# Root and independent review: field interpolation on saturated boards

2026-12-04. Sources: SATURATED_NEGATIVE_FIELD_INTERPOLATION.md (aecbe8d1c1b40b8f8a63ce93b2d1ea0fd85fcb88) and SQUARE_AUXILIARY_FIELD_OBSTRUCTION.md (e4ba3c88f173844e6fca15ee51fa7268a516d7cc).

## Physical negative-radius theorem

Root read the full field-interpolation proof. The independent saturated-positive proof agent also read it and reran its exact checker. Verdict: PASS as ordinary mathematics. The theorem covers every saturated k by n board with n >= 7k/5 and relative disks |u+A| <= 10^(-8) A for 0 < A <= 1. At n >= 2k the relative radius is 10^(-5). The established origin disk completes an absolute positive-width neighborhood of [-1,0].

The physical prefactor and endpoint masses agree with the original stage integration. Frozen endpoints add nonnegative real background; their field weights are constants in the remaining partition. Every reference field decreases with the endpoint, so its empty mass increases and each tail decreases. The induction therefore retains the actual allowed background and field family.

Products of smaller-system ratios have decreasing real centers c_j and errors in (1-c_j) times the E disk. Taking the average center C and the conditional tail center t gives C >= b_i+(1-b_i)t. Root checked the exact inequality (C+t-2Ct)/C^2 <= 1/b_i: it decreases with C, and at the lower endpoint its nonnegative difference is b_i^2 t+(1-b_i^2)t^2. The denominator perturbation is bounded before any current-size ratio is used.

Current-size nonvanishing is proved simultaneously for every positive field. Thus differentiating along a changing field is legitimate. Projection of the complex mean onto the real interval [0,mu_l] is continuous and is its nearest point; its distance is bounded by the sum of the single-label estimates. Integrating this derivative along the real interval (0,1] uses a continuous logarithm only along that interval.

The comparison weight H is positive and increasing. Its covariance with the decreasing error y^(-v_l)-1 is nonpositive under the real measure proportional to y^(Q_0). This yields the relative reciprocal error v_l/(Q_0+1-v_l). The resulting free real coefficient h is strictly between zero and one and restores the precise induction disk. The empty set satisfies the same calculation with zero occupancy, so there is no circular base case.

For the aspect estimate, each summand A[1+A n/(d+i)]/[(1+A)(d+l)] increases in A and decreases in n. The harmonic sum is bounded by its decreasing-function integral. Root checked the derivative of the displayed aspect function and the resulting maxima at x=1 for r=7/5 and r=2. The independent root run of check_saturated_negative_field_interpolation.py passed both rational certificates with exit zero.

## Why the field family cannot simply reach the square

Root separately checked the singleton obstruction. The exact denominator factors through the bounded root alpha of alpha(k+1-alpha)=uk. The two gamma ratios in D_j reproduce every factor of q_l/(q_l+1). Their uniform asymptotic yields the stated Riemann-sum limit for k^(-u)S_k(u).

The left endpoint bound has exponent -A' with A'<1, so its mass vanishes uniformly. The right endpoint is bounded and also vanishes in the Riemann limit. Replacing alpha by u costs only a bounded exp(O(log(k)/k)) factor, including endpoint indices. The limiting coefficient is positive at -A.

For u=-A+i t/log(k), the normalized ratio converges uniformly to a positive constant times exp(i t). Its real part is negative throughout [3pi/4,5pi/4], and its endpoint imaginary parts have opposite signs. The intermediate value argument therefore gives an exact negative-real ratio, not an approximate zero. The chosen field lies in (0,1) for sufficiently large k because A<1. It cancels the singleton partition exactly.

This is an obstruction for an enlarged auxiliary family, not a zero of the physical all-label matching transform. Neither manuscript settles the unrestricted complex disk, and neither supplies a Lean or official checker verdict.
