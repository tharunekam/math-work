# Separated two-band slope masks: sharp unequal-slope decoding

Research only; exact root Erdos661.erdos_661 remains open. This is a separate construction scope while generation 159 owns the foreground angular-budget work. Neither registry, aggregate checker nor shared state is edited.

## Exact theorem

Let real polynomials P,Q have degree at most d, let M>2d, and put
\[
  X(P,\lambda;z)=P(z)(1+\lambda z^M),\quad |z|=1,\quad P\ne0,\ \lambda\in\mathbb R.
\]
Allow arbitrary finite masks, nonuniform quotas, arbitrary real coefficients and real slopes. Assume that evaluation at the chosen z decodes autocorrelation on the complete cross-difference set: equality of attained squared moduli implies equality of the Laurent polynomials H H*, where H* is substitution z->z^{-1}. This is an actual hypothesis, not a replacement of the attained palette by a formal envelope. For every finite choice of masks it holds at all but finitely many unit-circle parameters (also avoid roots of endpoint differences). Rational unit-circle angles are dense, so exact coordinate sets exist. The hypothesis is separately checked for all finite experiments.

Fix a nonzero pin P at slope lambda, and consider a target Q at slope mu != lambda. Write
\[
 U=P-Q,\quad V=\lambda P-\mu Q,\quad H=U+z^M V.
\]
In the field of real rational functions, the disjoint supports [-d,d], [M-d,M+d], and [-M-d,-M+d] give from a fixed label H H* the invariants
\[
 S=UU^*+VV^*,\quad T=VU^*,\quad C=T+T^*.
\]
The two values X=UU*, Y=VV* are the roots of x²-Sx+TT*, hence there are at most two ordered choices (X,Y), including zero or repeated roots. This statement is in the rational-function field, not merely at one numerical evaluation.

Put N=PP*. Since V-mu U=(lambda-mu)P, any target must satisfy
\[
 (X-N)\mu^2+(2\lambda N-C)\mu+(Y-\lambda^2N)=0.
\]
For an ordered choice that is actually realized by a target with Q != 0 and mu != lambda this polynomial is nonzero. Indeed if all three coefficients vanish, then
\[
 (V-\lambda U)(V-\lambda U)^*=Y-\lambda C+\lambda^2X=0.
\]
The field has no zero divisors and * is an automorphism, hence V=lambda U, contradicting (lambda-mu)Q != 0. Therefore at most two distinct real values of mu can occur for each ordered choice. For each such mu, multiply V-mu U=(lambda-mu)P by conjugation and then by U:
\[
 (\lambda-\mu)P^* U=T^*-\mu X.
\]
The coefficient on the left is nonzero; U and therefore Q=P-U are uniquely recovered. No factorization of U,V or coprimality is required. This proves the sharp actual pinned capacity **four** for unequal slopes.

If disjoint balanced masks of size n have K attained labels and K<n/8, then at each A pin at least n-4K>n/2 B points must have its slope. Two distinct slopes in A are impossible. All A therefore have one common slope. By symmetry any B pin at a different slope would have n<=4K, contradiction. Thus either both colors have one common slope or K>=n/8. A common slope is only multiplication by the fixed factor 1+lambda z^M, i.e. a similarity provided it is nonzero. Disjoint slope sets give K>=n/4 directly. The result does not exclude genuinely higher-rank bands whose second polynomial is not a real scalar multiple of the first, nor parameters where scalar evaluation merges distinct Laurent signatures.

Sharpness: P=10, lambda=2, with four targets (Q,mu Q)=(9,17),(11,23),(7,19),(13,21). The differences (U,V) are (1,3),(-1,-3),(3,1),(-3,-1). All have S=10,T=3, and the four target slopes are distinct and not 2. These are actual equal distances at every nondegenerate unit-circle parameter. The replay adds three more A points, giving a complete disjoint balanced 4+4 configuration with 13 attained labels and a fiber of size four. Multiplying every polynomial by any common nonzero polynomial preserves sharpness (increase the band gap accordingly).

## Positive homometric fan construction and exact common-slope control

For b_j=j+2, j=0,...,d-1, choose independently f_j=1+b_j z or b_j+z. Put H_e=product f_j. The 2^d polynomials are distinct by their distinct real roots, and H_e H_e* is independent of e. With common slope 1, A={H_e(1+z^M)} and B={-H_e(1+z^M)}, actual labels under exact decoding number exactly (3^d+1)/2. Proof: the norm of H_e+H_f equals 2W+W(r+r^{-1}) where W=H_e H_e* and r=H_e/H_f. The r values correspond to the 3^d signed difference words (distinct irreducible linear factors and unique factorization). Equality of r+r^{-1} forces r' in {r,r^{-1}} by the quadratic equation; only the neutral word is fixed by inversion. All pins are injective: for fixed e, the inverse difference word cannot arise for a different f because each coordinate has only its fixed allowable nonzero sign. This control gives actual counts, not an upper envelope.

For t centers choose positive constants c_j far apart (the implementation uses c_j=4j(1+max ||H_e||_1)). A has the t centers (c_j, slope 1) and all t*2^d fan points (c_j+H_e, slope 2); B reverses the slopes. All nonzero polynomials and slope pairs are distinct across and within colors. The polynomial pairs remain disjoint after any exact-decoding parameter additionally avoiding endpoint coincidences. At every center in either color there are 2^d opposite targets at one actual distance, from H_e H_e* invariance. Every mixed pair, including different center groups and unequal slopes, is counted in the scripts. Thus balanced n=t(1+2^d), with t large-fiber pins per color, genuinely growing fiber multiplicity and growing number of such pins if t grows. This does not imply a growing fraction of large-fiber pins. By the theorem K>=n/8, so no root-scale compression is possible in this exact-decoding model.

The nonhomometric comparison uses b_j-z instead of b_j+z in the flipped factor. Same degrees, cardinalities and slope quotas; not a radius-matched or optimal lattice control. The mixed-slope factor-mask comparison alternates slopes 1 and 2 across signs. The control intentionally removes the homometry; no asymptotic improvement over the ordinary square grid is claimed.

## Genuine multiblock arithmetic realization

Choose gamma as a product of one Gaussian prime above each of distinct split rational primes p, and z=gamma/conj(gamma). For any fixed finite polynomial family with integer coefficients, choose the p larger than every absolute coefficient of every point and mixed difference. Include as many widely separated blocks as desired, with the sum log(p)/p growing (classical divergence for split primes; for each finite stage choose blocks after the coefficient bound). A final private split prime can avoid the finite exceptional z values: the ratios pi/conj(pi) for distinct split primes are distinct by Gaussian unique factorization. Thus exact decoding and disjointness hold. This uses only finite avoidance, not a claim that every parameter decodes.

Set D=M+d and multiply points by conj(gamma)^D, obtaining actual Gaussian integer coordinates. Their radius R is at most B |gamma|^D, where B is the maximum coefficient l1 norm. With the rational evaluation denominator q=N(gamma)^D, R/q <= B/sqrt(q), which can be made arbitrarily small. The leading term of a degree-D point with coefficient nonzero mod every selected p proves exact reduced rational denominator q: at the Gaussian prime dividing conj(gamma) the numerator is c_D gamma^D mod that prime. This prevents calling an arbitrary inflated modulus the period.

In the fan construction a center-to-corresponding-fan edge has nonzero constant and degree-D coefficient, so its cleared squared norm is a unit at every selected prime p. The center-to-center edge at the same c_j and distinct slope is a monomial of degree M; its squared norm is c_j² N(gamma)^D. With primes larger than all coefficients its p-valuation is exactly D. Consequently there are genuine pair-dependent selected divisors; no common selected prime divides the spectrum and no common Gaussian factor at selected primes can be removed from all displacements. Arbitrarily growing weighted mass and raw subperiod radius are compatible with these masks, but most edges need not have any of the selected factors. This is not a uniform cover construction, nor an estimate of a divisor-count envelope. Unselected common factors may exist; do not claim primitive spectra for the full asymptotic family.

## Exact replay and review

two-band.js uses explicit Gaussian monomial bases, full BigInt squared distances and full autocorrelation coefficient vectors. It checks bijectivity of attained scalar labels and formal autocorrelations for the chosen angle. replay.js separately constructs the factors and uses homogeneous Horner evaluation, sorts each pinned fiber, counts actual labels and prime valuations, and verifies the sharp four-slope example with complete mixed pairs. Both replay all 36 configurations (68,100 complete mixed pairs per implementation). Both colors' large-fiber center counts, all palette sizes and max unequal-slope fibers agree. The replay also verifies raw R<q in every finite case; only five finite cases have squared-spectrum gcd one (the other cases are not called primitive). The six selected prime norms are 5,13,101,109,1009,1013; finite examples do not establish divergent mass on their own. At d=6,t=2, n=130, K=16645 versus comparison 16771, two actual 64-point pinned fibers in each color. All six selected primes have actual valuation range 0 to 19 in that case. This is very far from the required asymptotic compression.

Review: the ordered-pair ambiguity is at most two, not a separate free sign choice; recovery of U uses fixed P* and a distinct slope. Degenerate quadratic cannot arise for a nonzero target at an unequal slope. Zero U or V is allowed. The global majority argument uses strict K<n/8 and does not rely on uniform quotas. At an exact-decoding parameter the full labels, not only formal signatures, control every fiber. The finite examples have no accidental signature mergers. The separately implemented replay and proof review were done by the same worker, not an external reviewer.

Four elementary field identities and a three-root lemma are staged in TwoBandSlopes.lean. They are not a full Lean formalization of the polynomial separation argument. No local Lean available, no hosted aggregate modification or new checker claim while the foreground lease is active. Existing 898-declaration research acceptance remains research-only. Balanced exact root unresolved; preserve epsilon/H criterion.
