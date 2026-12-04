# Principal exhaustion of sixth moments under a full integer core

Worker w34 / Erdos 241. This is a conditional analytic result about integer B3 arrays, not a solution of the root theorem. It strengthens RESEARCH_STATIONARY_CORE_PROJECTION.md. Neither symmetry of the spatial profile nor attainment of White's scalar threshold is required.

Let m_j^3/N_j -> lambda>0 and N_j -> infinity for B3 sets in [1,N_j]. Suppose their signed sumsets A_j+A_j-A_j miss o(N_j) integers in [1,N_j]. After extraction let mu be the centered spatial weak limit on I=[-1/2,1/2], and let W_f be the circularized weak field on H=L^2(mu) as in the stationary note. Write e_t(x)=exp(2 pi i t x), W(t)=W_(e_t), v_f(z)=integral f(x)e_z(x)dmu(x), and G_f for the isonormal proper complex Gaussian comparator. For every finite family of continuous filters f_i and every polynomial P of total degree at most six on their complex coordinates,

    E P(W_fi) = E P(G_fi) - lambda integral_R E_U P_6(U v_fi(z)) dz,    (1)

where P_6 is the top homogeneous degree-six part (zero at smaller degree), and U is uniform on the unit circle. This is an exact limiting moment law, not a Gaussian limit theorem. It applies simultaneously to balanced moments of the fields without circularization; no unbalanced uncircularized sixth-moment formula is asserted. The signed core hypothesis holds at White saturation by the earlier variational argument.

## The extra functional

For a real homogeneous polynomial Q of degree six in any finite family, define L(Q) as Gaussian expectation minus the weak-field expectation minus the explicitly reserved central integral in (1). This is a consistent linear functional on polynomial *expressions in filters*: expressing a filter as a linear combination gives the same value in all three terms. Complex values are handled by linear extension. The nonnegative-polynomial reservation argument proves L(Q)>=0 for every globally nonnegative Q. For each coordinate family, it is represented by a finite positive measure on the complex unit sphere: restrictions of homogeneous degree-six forms include 1 via ||z||^6; nonnegative on the sphere means nonnegative everywhere. A positive functional on this finite-dimensional subspace of continuous real functions has norm L(1); extend preserving the norm and constant by Hahn-Banach and apply Riesz representation. Here L(1) refers to the constant restriction, not a claimed nonzero zeroth-order loss. Thus Holder, Cauchy-Schwarz for homogeneous cubics, and Minkowski for the seminorm ||f||_L=L(|W_f|^6)^(1/6) apply on every finite family. Moreover

    ||f||_L <= 6^(1/6)||f||_H.

Use completion to treat arbitrary H filters, including piecewise spectral projections: all the needed degree-six multilinear forms are continuous by Holder and the same bound. For the principal term, weighted scalar sixth Fourier norms are bounded by the Gaussian sixth budget for continuous filters, so completion gives a consistent extension as well. No single stationary probability representation of the L functional or finite time L^4 norm is assumed.

Set D(t)=|W(t)|^2 W(t) as a formal cubic in filters. In the seminorm given by L(|cubic|^2), t -> D(t) is continuous and bounded, by telescoping its three factors and Holder. Integrals against L1 time kernels are well-defined there. Every smooth multiplier phi supported in the interior of I gives a null filtered cubic, i.e. the L-seminorm of the integral of the time kernel against D(t) is zero. Here a time kernel k tests spectral multiplier Phi(s)=integral k(t)e(ts)dt. To see this assertion, the centered mixed Wick cubic (|W|^2-2)W has Gaussian covariance 2 times the signed triple spectral probability with density h=d(mu*mu*mu-tilde)/ds. Its weak projection is zero on the core. In the extra functional, the lower-degree centering does not change the sixth discrepancy (all lower degree moments converge to Wick); the principal debit is lambda integral |phi|^2 h^2 by Plancherel. On int I the finite signed count and o(N) holes give lambda h=2 Lebesgue-a.e.; the Gaussian budget 2 integral |phi|^2h equals this debit. These identities also follow by approximating time integrals by finite sums in the bounded mixed cubic tensor norm. The finite signed cap globally gives h bounded. In particular mu has no atoms, including at the two endpoints of I.

## A test which vanishes to second order at both endpoints

Choose a nonnegative real Schwartz function p with p(0)>0 and Fourier transform smooth, supported on [-1,1] (for example take the squared modulus of an inverse transform supported initially on [-1/2,1/2]). Put p_eps(t)=p(eps t), not normalized. Define

    b(x)=1+cos(2 pi x),
    BW(t)=W(t)+(W(t+1)+W(t-1))/2 = W_(b e_t).

For eps small, let b_eps be b on [-1/2+2eps,1/2-2eps] and zero elsewhere. The quadratic endpoint zero gives ||b-b_eps||_infinity <= C eps^2. For every fixed anchor filter a in H,

    integral p_eps(t) L(|W_a|^2 D(t) conj(W_(b_eps e_t))) dt = 0.      (2)

Indeed, with eps fixed, partition the compact support of b_eps into small bins and choose representatives x_l in the support. Replace W_(b_eps e_t) by sum_l e(t x_l) W_(b_eps 1_bin_l). For t in any fixed compact interval this approximation converges uniformly in H: the multiplier error is bounded by ||b_eps||_infinity times the uniform variation of x -> e(t x) on bins. Globally its H norm is bounded uniformly (the bins are disjoint). The errors in the integral tend to zero by Holder, boundedness of all other filter norms and dominated convergence against |p_eps| at this fixed eps. For each bin the time kernel p_eps(t)e(-t x_l) tests D on [x_l-eps,x_l+eps], strictly inside I. This integral is a null cubic; pairing it with the fixed anchor cubic |W_a|^2 W_(b_eps 1_bin_l) vanishes by Cauchy-Schwarz. This proves (2).

Replacing b_eps by b in (2) costs O_a(eps^2) in absolute value per unit of time by Holder. Since ||p_eps||_1=||p||_1/eps, the resulting integral has absolute value O_a(eps). The constants here depend on the anchor norm and the fixed p, not on any unproved stationarity or mixing of escaping profiles.

## Uniform convexity and the second-difference cancellation

For complex z,w one has

    Re(|z|^2 z conj(z+w)) >= (|z|^4-|w|^4)/4 + |z+w|^4/12.            (3)

For verification, put h=-(z+w). The remainder in |z+h|^4-|z|^4-4Re(|z|^2 conj(z)h) is 2|z|^2|h|^2+(2Re(conj(z)h)+|h|^2)^2. For h nonzero this divided by |h|^4 is at least 2a^2+(2a+1)^2 >=1/3 where a=Re(conj(z)h)/|h|^2. The claimed coefficient follows after division by four.

Use (3) with z=W(t), w=W(t+1) and w=W(t-1); average the inequalities, multiply by |W_a|^2 and apply the positive homogeneous functional L. Integrate against p_eps. Define F(t)=L(|W_a|^2 |W(t)|^4); this is nonnegative and uniformly bounded by Holder. The integrated contribution of the difference of fourth powers is

    (1/4) integral [p_eps(t) - (p_eps(t-1)+p_eps(t+1))/2] F(t) dt,

of absolute size O_a(eps), since the L1 norm of this second difference is at most ||p_eps''||_1/2=eps ||p''||_1/2. In combination with (2) and its O(eps) replacement error we get, for either sign,

    integral p(eps t) L(|W_a|^2 |W(t)+W(t +/- 1)|^4) dt <= O_a(eps).

The integrands are nonnegative. Fatou as eps decreases to zero and p(0)>0 show that the continuous nonnegative function in the integral vanishes identically. Continuity follows from filter-norm continuity and Holder, with the fixed anchor a unchanged. Choose in this conclusion the fixed anchor a=e_u+e_(u+1) and evaluate at t=u. Then

    ||e_u(1+e_1)||_L=0 for every u.

The linear span of these filters is dense in H: orthogonality to every e_u(1+e_1) forces the finite measure with density (1+e_1) times the conjugate of the orthogonal vector against mu to have identically zero Fourier transform. The multiplier 1+e_1 vanishes on I only at its two endpoints, which are mu-null. By Minkowski and the H bound the seminorm is therefore zero for every filter. Holder then annihilates every joint homogeneous degree-six monomial. All lower degrees already have their Gaussian limits by uniform integrability under the sixth-moment bound and B3 pairing, with the independent phase removing unbalanced terms. This proves (1).

The proof uses the quadratic rather than merely linear endpoint zero, the positive local time weight, and cancellation of the first-order window shift between +1 and -1. Replacing any of these by an unqualified unweighted time-L4 pairing on hypothetical spike paths would not justify full principal exhaustion. The resulting exact sixth-order law still does not exclude a dependent diffuse limit process or prove any gap below the scalar density threshold.
