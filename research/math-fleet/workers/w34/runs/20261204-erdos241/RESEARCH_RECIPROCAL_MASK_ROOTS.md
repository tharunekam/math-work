# Reciprocal roots and the phase of actual B3 masks

Written research for w34 / Erdos 241. This note concerns actual integer polynomials, not the exact periodic critical-polynomial model in the sideband note. A positive lower bound on the number of non-reciprocal roots does not establish that the two models contradict one another; nor does an exact gcd estimate control roots which become near reflections at microscopic scale.

## A positive fraction of roots not shared with the reciprocal

Translate a B3 set to A in [0,d], min 0, max d, m=|A|. P(z)=sum_{a in A}z^a, P*(z)=z^d P(1/z), r=deg gcd(P,P*). The analytic field used for proof is deterministic up to uniform circle rotation theta. Define

    Z=P(e(theta))/sqrt(m),
    W=sum (a/d-1/2)e(a theta)/sqrt(m),
    X=|Z|^2, V=|W|^2, J=Re(W conj Z).

Here e(s)=exp(2 pi i s). Assume a sequence m tends to infinity and the empirical measures of a/d converge to a symmetric measure of variance sigma^2>0 on [0,1]. This covers a scalar-saturating subsequence: the minimizing spatial measure is symmetric and spans the full unit interval, so d/N -> 1 there. Then

    liminf (d-r)/d >= sigma/4.                                         (1)

Indeed the rational function U=P/P* on the circle has unit modulus after canceling shared roots and extends without poles or zeros on the circle. Its normalized angular variation is at most d-r. To check this factor by factor, write U as a unit phase times a product of disk Blaschke factors and their inverses: each reduced zero inside the disk contributes one factor, and each reduced zero outside contributes the inverse factor of its reciprocal-conjugate inside. Each factor has monotone argument with total unsigned change 2 pi, so the normalized unsigned argument change for the product is at most the number d-r. On the circle U=e(-d theta)P/conj P. Differentiating its argument away from the finitely many mask zeros gives

    (d-r)/d >= 2 integral |J|/X dtheta.                                 (2)

The integrand is defined arbitrarily at the finitely many X=0 sites. Put A0=integral J^2, B=integral J^2 X, C=integral J^2 V. On the probability measure J^2/A0, since |J|<=sqrt(XV),

    integral |J|/X >= A0 E_tilt[X^(-3/2) V^(-1/2)]
                     >= A0^3/(B^(3/2) C^(1/2)).

The last step is Jensen (the positive function is jointly log-convex). Balanced polynomial moments up to degree six for (Z,W) converge to those of independent proper complex Gaussians of variances 1 and sigma^2: integer B3 forces only the equal-multiset permutations, the repeated-index errors are O(1/m) for these bounded weights, and the centered covariance tends to zero by symmetry. This calculation uses only balanced moments and is valid without inserting a separate circular random phase. Conditioning on either Gaussian gives A0 -> sigma^2/2, B -> sigma^2, C -> sigma^4. Substituting proves (1). All roots on the circle are shared roots, so (1) in particular forces a positive non-unimodular fraction.

## No half-degree conclusion from this one-jet moment test

One cannot assume that the Gaussian comparison determines E|Re(W/Z)|. An explicit angular moment comparison illustrates this even if *all* joint moments through degree six match. For variances both one, choose uniformly one of the six vertices of a regular octahedron on the Bloch two-sphere. Keep the positive and negative x-axis directions; rotate the y,z coordinate axes about x by 45 degrees so no chosen vertex is at the north/south pole. A unit vector (v1,v2) in complex two-space representing a vertex n satisfies 2 Re(v2 conj v1)=n_x and 2|v1|^2=1+n_z. Give it an independent uniform circle phase and multiply by an independent radius having the standard two-dimensional proper complex Gaussian radial law. This vector matches the Gaussian moments through degree six: unbalanced moments vanish by phase, and balanced (j,j) monomials are polynomials of degree at most j in the entries of vv*, hence in n. For j<=3, the octahedron agrees with uniform spherical measure (first and third tensors zero by antipodal symmetry and second tensor the isotropic one); the complex Gaussian angular law maps to uniform spherical measure, as follows from invariance or direct parametrization. Yet E|Re(v2/v1)|=1/3: only the two x-axis directions contribute and both have ratio of absolute real part one. Scaling the second coordinate by sigma gives sigma/3. This is a moment model, not a B3 polynomial or a stationary trajectory. It prevents deducing a lower bound strictly greater than sigma/3 for that ratio integral from the two-jet moments alone.

## Finite exact structure and computational scope

The d by d coefficient matrix B of

    [P(z)conj P(w)-P*(z)conj P*(w)]/[1-z conj w]

is an integer Hermitian Bezoutian. Its rank is d-r: equivalently, replace the second variable by its reciprocal and reverse its d coefficient columns to obtain, up to a sign, the ordinary Bezout matrix; factoring a common gcd multiplies by its polynomial convolution maps, while the reduced relatively prime Bezout matrix is nonsingular. Off the diagonal there is an especially direct B2 formula. If i=j+k>j and k=a-b for a,b in A, a>b, the pair is unique, and

    B_(j+k,j)=1_{j>=b} - 1_{j>=d-a}.

Other off-diagonals vanish. Each occupied diagonal has exactly |d-a-b| nonzero entries in one interval. At j=j the value is #(A intersect [0,j]) - #(A intersect [d-j,d]). Consequently

    tr(B^2)=sum_j B_jj^2 + 2 sum_(a>b in A) |d-a-b|.

For exactly four labels, every shared complex root is actually a root of unity: if alpha is shared, the four nonzero powers u_i=alpha^{a_i} have both sum u_i=0 and sum 1/u_i=0. Their monic quartic has zero first and third elementary symmetric functions and so is even. The powers come in opposite pairs; each such pairing makes a positive power of alpha equal -1. The B2 property also implies these roots are simple: the derivative at a root could vanish only if the two positive exponent gaps in the antipodal pairing have equal magnitudes, impossible for distinct B2 differences. This four-label observation is not extrapolated to general m.

An exact finite search enumerated every primitive translated integer B3 set A with 0 in A, 3<=|A|, d<=72. The counts by m=3,4,5,6 were 1,584; 41,422; 319,924; and 115,104; no larger example arose in this range. The maximum ratios r/d by m were 2/5, 7/15, 11/35, 7/23 respectively, attained for (0,1,5), (0,1,6,15), (0,14,29,50,70), (0,1,40,56,65,69). The search enumerated allowable new largest labels, retaining a branch exactly when all new multiset triple sums were distinct and avoided old sums. Monicity over Z makes degree of gcd modulo two an upper bound for rational gcd degree; exact Z-polynomial gcd was needed at 613 nodes, with 477,421 other primitive candidate masks eliminated from improving their column maximum or reaching 1/2 by the binary bound. No r/d>=1/2 was observed. These small maxima do not prove any general upper bound below one half, or any limiting statement on real zeros. Rational-grid vanishing is separately treated in the cyclic/Ramanujan note.
