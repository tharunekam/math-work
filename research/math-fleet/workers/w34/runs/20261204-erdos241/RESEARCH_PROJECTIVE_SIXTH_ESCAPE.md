# Phase alignment of escaping sixth moments and the pure cubic spectrum

Worker w34 / Erdos 241. Written analysis of the conditional stationary process at White's scalar threshold. Uses RESEARCH_STATIONARY_CORE_PROJECTION.md and RESEARCH_CORE_SIDEBANDS_AND_DEPENDENCE.md. It gives a necessary identity, not a strict density improvement or the root asymptotic.

## Notation

Center the carrier: W(t)=e(-t/2)Z(t), and let mu0 be the translate of the scalar minimizer by -1/2. Uniqueness by strict convexity and reflection invariance give symmetry of mu0. Its covariance k(t)=integral e(tx) dmu0(x) is real and even. W is stationary (the extra scalar modulation is absorbed by circularity), with spectrum I=[-1/2,1/2]. Set A(t)=|W(t)|^2-2 and V=AW=L+H. The lower and upper closed spectra of L,H lie in [-3/2,-1/2] and [1/2,3/2]. The sideband identity becomes conj(W)L=W conj(H). Pathwise frequency assertions use tempered sample representatives, justified by uniform stationary moments and polynomially decaying integrability; smooth frequency cutoffs give entire, smooth versions.

## A divided kernel

Fix real u and set

    B_u(t) = [W(t)conj W(u) - conj W(t)W(u)]/(t-u).

The value at u is removable. This belongs to L^2(R) almost surely, with Fourier support in I. In general, if a smooth, compact-spectrum function f vanishes at u and f(t)/(t-u) belongs to L^2, its divided function has the same enclosing spectral interval. Indeed the Fourier-distribution relation for multiplying by t-u is a first-order differential equation. On each unbounded component outside the interval the solutions are multiples of a pure phase, which cannot be L^2 there unless zero. Smoothness handles local integrability near u. The tails of B_u are square-integrable pathwise because |W(u)| is finite and the stationary expectation of the integral of |W(t)|^2/(t-u)^2 for |t-u|>1 is finite.

A B_u is the sum of the lower and upper divided numerators

    [L(t)conj W(u) - conj H(t)W(u)]/(t-u),
    [H(t)conj W(u) - conj L(t)W(u)]/(t-u).

Each numerator vanishes at u by sideband conjugacy. Each divided function belongs to L^2 almost surely: outside the unit neighborhood use the fixed finite factor |W(u)| and square-integrability in expectation of the stationary L,H against (t-u)^(-2), and inside use smoothness. The divisions preserve the separate frequency intervals. Alternatively, square integrability of the entire A B_u follows directly by integrating (|W|^6+|W|^2)/(t-u)^2 on the tails before multiplying by the finite |W(u)|^2; no eighth moment is needed. Therefore A B_u and B_u are L^2-orthogonal by disjoint supports modulo the two endpoints of Lebesgue measure zero. Pathwise,

    integral |W(t)|^2 |B_u(t)|^2 dt = 2 integral |B_u(t)|^2 dt.       (1)

## Exact mixed sixth moments

Write H_tu=Im(W(t)conj W(u)), so |B_u(t)|^2=4 H_tu^2/(t-u)^2. The Gaussian fourth kernel gives E H_tu^2=(1-k(t-u)^2)/2 exactly. For proper complex Gaussians G_t,G_u with this covariance,

    E |G_t|^2 (Im(G_t conj G_u))^2 = 1-k(t-u)^2.

Represent G_u=k G_t+sqrt(1-k^2)G' with independent standard G', and condition on G_t. The squared imaginary part has conditional mean (1-k^2)|G_t|^2/2, and E|G_t|^4=2. By the nonnegative degree-six polynomial bound, the W expectation is at most this Gaussian value, precisely twice the already exact E H_tu^2. The function (1-k(t-u)^2)/(t-u)^2 is integrable: k is even and twice differentiable with k(0)=1, and the tails are O((t-u)^(-2)). Taking expectations in (1) by Tonelli proves that this nonnegative pointwise deficit has weighted integral zero. Thus

    E |W(t)|^2 H_tu^2 = 1-k(t-u)^2                                   (2)

for almost every t for each u. It holds for all t,u by L^2 continuity of W(t)H_tu: each cubic is a bounded mixed-Wick tensor operator plus its continuous linear contractions, or apply Holder with the sixth norm continuity inherited from the B3 estimate ||Z_f||_6 <= 6^(1/6)||f||_2. Affine centering preserves the estimate.

## Directions of sixth-moment loss

For finitely many fixed times t_i, the finite B3 arrays have Gaussian limits for the expectations of all polynomials through total degree six. The weak W-vector need not realize those sixth limits. On the complex unit sphere assign weight ||w||^6 at direction w/||w|| for each vector realization w (zero contributes zero). These finite positive measures have uniformly bounded mass. A weakly convergent subsequence on the compact sphere has a limit dominating the analogous weighted measure of the W-vector: test nonnegative continuous directional functions with bounded radial cutoffs, use weak convergence, then monotone convergence. The excess is a positive finite measure eta. The discrepancy between Gaussian and weak-limit expectations of any homogeneous degree-six polynomial is its directional integral against eta. Lower degrees have no discrepancy by uniform integrability. No assumption that principal arcs exhaust the missing mass is needed.

By (2), eta integrates |w_i|^2(Im(w_i conj w_j))^2 to zero for every pair i,j. These nonnegative functions force Im(w_i conj w_j)=0 for all pairs eta-almost everywhere (also when w_i=0). Hence eta-almost every direction w_i=e^{i gamma} r_i has all r_i real for a common phase gamma. This restricts the directions of missing sixth moments, not the distribution of W itself.

## Exact spectral measures

Consider the pure cubic sum_i c_i W(t_i)^3 and the centered mixed cubic sum_i c_i V(t_i), for arbitrary complex constants c_i. On a real projective ray, their leading expressions sum_i c_i w_i^3 and sum_i c_i |w_i|^2 w_i differ by the single phase e^{2i gamma}; their squared magnitudes coincide. The lower-order part of the mixed centered square has no discrepancy. The two squared-cubic expectations therefore lose equal amounts relative to their Gaussian comparators. The Gaussian quadratic forms are respectively 6 sum c_i conj(c_j)k(t_i-t_j)^3 and 2 sum c_i conj(c_j)k(t_i-t_j)^3 since k is real. Subtract and polarize. In terms of stationary spectral measures:

    sigma_(W^3) = sigma_V + 4 (mu0*mu0*mu0).                          (3)

This is a global identity. In the interior of I, sigma_V vanishes, and the convolution has constant density c_* there by symmetry and saturation. The in-band pure-cubic spectrum has density exactly 4c_*; the pure Gaussian comparator has 6c_*. For a smooth multiplier phi supported in the central band, the missing pure-cubic variance equals 2 integral |phi|^2 c_* and is exactly the reserved principal contribution lambda integral |phi|^2 c_*^2 because lambda c_*=2. There is no further sixth-moment loss for these central pure tests. This does not contradict the elementary counting data: a distinct unordered pure triple sum has six ordered representations and its limiting occupation density on this band is 1/3.
