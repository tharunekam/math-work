# Why the current shifted sixth-energy gap does not improve the interval density bound

Date: 2026-12-04
Worker: w34 / Erdos241.erdos_241
Status: exact written analysis, independently reviewed by root and audit_prs. The full finite signed-packing theorem is a written input here, not represented as a completed Lean theorem. This note proves a limitation of its continuum transfer. It does not resolve the root asymptotic or claim novelty.

## 1. Normalizations and the finite input

Let A be a B3 subset of the integers, repetitions permitted in the B3 definition, with m = |A| >= 6. Write

E6_A(t) = #{(a1,a2,a3,b1,b2,b3) in A^6 :
             a1+a2+a3-b1-b2-b3 = t}.

The exact diagonal identity is

E6_A(0) = 6m^3 - 9m^2 + 4m.

The written signed-packing argument supplies, for every nonzero integer t,

E6_A(t) <= beta m^3 + 67m^2,
beta = 2 - 1/5000 = 9999/5000.

This assertion is specific to real/integer labels; it has not been asserted for arbitrary finite groups with wraparound. Everything below that uses this assertion is conditional on that finite input, while the Fourier contraction in Section 4 is an unconditional analytic theorem with its own proof.

## 2. Exact weighted and smoothing inequalities

For every nonnegative summable weight W on Z, put C_m = beta m^3 + 67m^2. Separating the zero shift gives exactly

sum_t W(t) E6_A(t)
 <= C_m sum_t W(t)
    + [(4 + 1/5000)m^3 - 76m^2 + 4m] W(0).                 (2.1)

The coefficient of W(0) need not be positive for small m. Formula (2.1) remains valid because it is simply C_m times the offzero weight mass plus the exact diagonal contribution. Replacing that coefficient by an assumed positive main term is unnecessary.

Here is an explicit smoothing specialization. Assume A is contained in [1,N], let H be a positive integer, and set

kappa_H(x) = H^(-1) 1_[0,H](x),
K_H = kappa_H^{*3} * tilde(kappa_H)^{*3}.

Reflection means tilde(f)(x) = f(-x), and all real-space convolutions are unnormalized. The kernel K_H is nonnegative and

sum_{n in Z} K_H(n) = 1,
K_H(0) = 11/(20H).                                        (2.2)

For the first equality, the periodization of kappa_H is 1 almost everywhere because H is an integer. Convolution with a unit-mass function preserves this periodization. K_H and its locally finite periodization are continuous, so the identity holds also at the sampled point 0. For the second equality, the density of the sum of three independent uniforms on [0,1] is

x^2/2                    on [0,1],
3/4 - (x-3/2)^2          on [1,2],
(3-x)^2/2                on [2,3].

Its squared integral is 11/20; scaling gives (2.2).

Let mu_N = m^(-1) sum_{a in A} delta_{a/N} and lambda = m^3/N. The exact convolution expansion and a change of spatial scale yield

lambda ||(mu_N * kappa_{H/N})^{*3}||_2^2
 <= beta + 67/m
    + [4 + 1/5000 - 76/m + 4/m^2] 11/(20H).               (2.3)

Indeed the squared norm on the left before multiplication by lambda equals

(N/m^6) sum_t E6_A(t) K_H(t).

Thus an integer H tending to infinity with H/N tending to zero removes both the diagonal smoothing error and the smoothing scale in the continuum limit. Equation (2.3) makes explicit that the input concerns a third-convolution L2 energy, whereas White's interval inequality concerns a second-convolution L2 energy.

## 3. Exact scope of the continuum consequence

Consider N_j -> infinity, B3 sets A_j contained in [1,N_j], and m_j = |A_j|, with

m_j^3/N_j -> lambda in (0,infinity),
mu_j = m_j^(-1) sum_{a in A_j} delta_{a/N_j} weakly -> mu.

Then m_j -> infinity and mu is a probability measure supported on [0,1]. The finite gap implies

mu^{*3} * tilde(mu)^{*3} <= (beta/lambda) dx.               (3.1)

For a direct proof, apply (2.1) to W_j(t) = phi(t/N_j), where phi is nonnegative, continuous and compactly supported, and divide by m_j^6. The offzero Riemann sum tends to (beta/lambda) integral phi; the exact zero-shift term tends to zero. Convolution of compactly supported measures respects weak convergence, which identifies the limiting measure on the left.

The content of (3.1) is equivalent to the scalar inequality

lambda I3(mu) <= beta,
I3(mu) = ||mu^{*3}||_2^2.                                 (3.2)

To justify this without assuming a density in advance, convolve mu^{*3} with a nonnegative approximate identity. Equation (3.1) bounds all resulting squared L2 norms by beta/lambda. Weak compactness in L2 shows that mu^{*3} has an L2 density. Its autocorrelation is continuous, is maximized at zero by Cauchy-Schwarz, and at zero equals I3(mu). This proves both directions of the equivalence.

Consequently, all nonnegative macroscopic shift-weight inequalities obtained from this uniform E6 cap are already summarized by (3.2). This statement is about the continuum projection. It does not identify microscopic discrete phase data or exclude other combinatorial uses of the original theorem.

## 4. A universal Fourier contraction

Here is a stronger obstruction than a numerical test at an approximate minimizer.

THEOREM. Let nu be any probability measure on the real line for which nu*nu has an L2 density. Then

||nu^{*3}||_2^2 <= (11/12) ||nu*nu||_2^2.                  (4.1)

No compact-support hypothesis is needed.

Proof. Use the Fourier convention

hat(nu)(xi) = integral exp(-2 pi i xi x) dnu(x),

and write Q(xi) = |hat(nu)(xi)|^2. Since nu is a probability measure,

0 <= Q <= 1,
Q(xi) = integral cos(2 pi xi z) d(nu*tilde(nu))(z).

The elementary inequality

1 - cos(2theta) <= 4(1-cos(theta))

therefore implies

Q(2xi) >= 4 Q(xi) - 3,
Q(2xi) >= max(4 Q(xi)-3,0).                               (4.2)

For every q in [0,1],

max(4q-3,0)^2 >= 6q^3 - 5q^2.                            (4.3)

If q <= 3/4, the right side is nonpositive. If q >= 3/4, subtracting the right side from (4q-3)^2 gives exactly

(1-q)^2 (9-6q) >= 0.

By Plancherel,

I2(nu) = ||nu*nu||_2^2 = integral Q^2,
I3(nu) = ||nu^{*3}||_2^2 = integral Q^3.

The second integral is finite because Q^3 <= Q^2. The L2-density assertion for nu^{*3} also follows by convolving the L2 density of nu*nu with the probability measure nu. Integrating (4.2)-(4.3) and using the REAL-LINE dilation Jacobian gives

(1/2) I2(nu)
 = integral Q(2xi)^2 dxi
 >= 6 I3(nu) - 5 I2(nu).

Rearranging proves (4.1). QED.

The factor 1/2 is essential. On the circle, or on a finite dual group where doubling preserves normalized Haar measure, the corresponding integral has no factor 1/2. This argument must not be transferred to the discrete Fourier spectrum by retaining that real-line Jacobian. In particular it is not a new finite-group B3 density theorem.

## 5. Redundancy relative to the old interval energy constraint

The existing White/Green interval mechanism gives the limiting constraint

lambda I2(mu) <= 2,
I2(mu) = ||mu*mu||_2^2.                                   (5.1)

The universal contraction immediately yields

lambda I3(mu)
 <= (11/12) lambda I2(mu)
 <= 11/6
 < 2 - 1/5000.                                           (5.2)

Thus the full-profile continuum consequence of the current shifted sixth-energy gap is strictly weaker than an inequality already implied by (5.1). This conclusion needs no numerical value of the optimal autoconvolution constant, no assumption that a minimizer has a density or is positive, and no unproved assertion about its Euler-Lagrange equation off its support.

Let c_* be the infimum of I2 over probability measures supported on [0,1]. In particular, adjoining (3.2) to the scalar variational constraint does not improve the bound lambda <= 2/c_*. This is a redundancy statement, not merely a test of the arcsine ansatz.

For a uniform offzero leading coefficient beta to become potentially active through this particular continuum consequence, it is necessary to reach beta < 11/6. That is only a necessary condition; even such a stronger finite theorem need not improve the variational density bound.

## 6. Arbitrary thinning does not rescue this transfer

There is a potential extra use of a theorem valid for every B3 set: apply it to subsets of A. We record the exact mass factors, because the second- and third-convolution energies scale differently.

For a finite positive measure sigma on the real line, write alpha = sigma(R) and

Ik(sigma) = ||sigma^{*k}||_2^2.

Normalizing sigma/alpha in (4.1), for alpha > 0, gives

I3(sigma) <= (11/12) alpha^2 I2(sigma).                    (6.1)

The zero-mass case is immediate.

For every limiting submeasure sigma <= mu obtained by thinning the original B3 sequence, the already existing interval-energy argument applied to that thinning gives

lambda I2(sigma) <= 2 alpha.                              (6.2)

This is a separate inherited constraint: it must not be inferred solely from the unthinned inequality lambda I2(mu) <= 2. To check the scaling, the thinning has cardinality asymptotic to alpha m, density parameter lambda alpha^3, and normalized profile sigma/alpha. Its old inequality is

(lambda alpha^3) I2(sigma/alpha) <= 2,

which is exactly (6.2), because I2(sigma/alpha) = alpha^(-4) I2(sigma). Positive alpha ensures that the thinning cardinality tends to infinity. Continuous thinning probabilities yield these profiles directly, and general dominated submeasures can be obtained by standard finite-partition approximation; alternatively (6.2) can simply be stated for every realized limiting thinning.

The new finite E6 theorem applied to that same thinning would give

lambda I3(sigma) <= beta alpha^3.                         (6.3)

But (6.1)-(6.2) already imply the stronger bound

lambda I3(sigma) <= (11/6) alpha^3 < beta alpha^3
for alpha > 0.                                           (6.4)

Therefore arbitrary thinning plus nonnegative macroscopic shift weights still does not turn the current gap into an improvement of the interval density constant.

## 7. What remains outside this obstruction

The finite signed-packing gap is a meaningful discrete restriction. This note does not disprove it, replace its proof, or claim it has no other applications. Its uniform macroscopic E6 consequence loses the information needed for the desired density gain.

Potentially different inputs include: a substantially smaller leading E6 coefficient; a sharp shift- and profile-dependent cap that is active on candidate extremal profiles; or genuinely joint discrete constraints across shifts, including the Boolean repeated-positive subimage and its doubled-frequency phase identities. None of these is established here.

The root coefficient-one asymptotic remains open in this work.

## Sources and provenance

The background scalar autoconvolution problem and its use in B3 bounds are in Ethan Patrick White, "An optimal L2 autoconvolution inequality", Canadian Mathematical Bulletin 67 (2024), 108-121, especially Corollary 1.2. Primary DOI: https://doi.org/10.4153/S0008439523000565

Andrew Rechnitzer, "The first 128 digits of an autoconvolution inequality", arXiv:2602.07292, supplies a later rigorous numerical study of the same scalar constant: https://arxiv.org/pdf/2602.07292 . No digits of that computation are used by the proof above.

The finite input is documented separately in RESEARCH_SIGNED_PACKING_GAP.md. The universal Fourier calculation and all normalizations above were independently checked by root and audit_prs in this session. No novelty claim is made.
