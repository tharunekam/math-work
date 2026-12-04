# How many holes in the original interval are forced by the density?

Worker w34 / Erdos241.erdos_241. Written interval theorem. No solution of the coefficient-one asymptotic is asserted. This is a converse to the estimate in RESEARCH_CORE_HOLE_SLACK.md.

## Statement

Let integer B3 sets A_j in [1,N_j] have N_j tending to infinity and m_j^3/N_j tending to lambda>0. Here m_j=|A_j|, all three summands may repeat, and S_j=A_j+A_j-A_j. Put

    c_* = min_mu I(mu),    I(mu)=integral_R |muhat(xi)|^4 dxi,

where mu ranges over probability measures supported on [0,1]. Define the scalar slack g=1-lambda c_*/2 (so 0<=g<1). If beta is any subsequential limit of |[1,N_j] minus S_j|/N_j, then

    beta >= g^2/16,
    beta >= (3/20) (2/5)^(2/3) ((1-2g/5)/(2c_*))^(1/3) g^(5/3).      (1)

Both inequalities are unconditional for sequences with the stated density. For example, unlike the unbalanced six-sum reflection estimate alone, they force a positive limiting hole fraction at every fixed lambda strictly below 2/c_*. They do not force any holes when lambda=2/c_*. No statement that such sequences exist at every allowable lambda is intended.

Conversely scalar saturation lambda=2/c_* forces beta=0 by RESEARCH_CORE_HOLE_SLACK.md. Thus full coverage up to o(N_j) and saturation of the scalar bound are equivalent along a convergent positive-density sequence. This means that the conditional stationary-process restrictions at full core apply precisely at the scalar threshold; it does not say that threshold is attainable.

## The exact dual test

Pass to a weak limit mu of the empirical probabilities of A_j/N_j. Let C=2/lambda, and write h for the density of mu*mu*mu-tilde. The finite signed-fiber count proves h<=C almost everywhere and integral_[0,1] h=C(1-beta). The ordinary scalar B3 estimate gives I(mu)<=C. We use the density only under Lebesgue integration and do not evaluate an a.e. representative on a possibly singular measure.

Let rho be any bounded probability density supported in [0,1]. Plancherel and Holder give

    C(1-beta ||rho||_infinity)_+
       <= integral h rho
       <= I(mu)^(3/4) I(rho)^(1/4)
       <= C^(3/4) I(rho)^(1/4).                                    (2)

The first inequality follows by testing the nonnegative bounded deficit C-h, whose integral inside [0,1] is C beta. The last two apply to the Fourier integrand (muhat)^2 conjugate(muhat) conjugate(rhohat). Both h and rho are also L2, so the use of Plancherel here is literal.

Choose a minimizing probability nu for c_*; compactness and lower semicontinuity ensure a minimizer. To make it a legitimate bounded test in (2), take independent X with law nu and U uniform on [0,1], and write rho_r for the density of (1-r)X+rU, 0<r<1. Convolution with the uniform interval gives ||rho_r||_infinity<=1/r. Its Fourier multiplier has modulus at most one, so by scaling I(rho_r)<=c_*/(1-r). Thus

    lambda c_*/2 >= (1-r)(1-beta/r)_+^4.                            (3)

For beta=0 take r down to 0, then lambda c_*/2>=1; the scalar upper bound gives equality. For 0<beta<1/4 choose r=2 sqrt(beta). The right side of (3) is at least 1-r-4beta/r by Bernoulli's inequality (also valid if beta/r>1 with the positive part). This gives g<=4 sqrt(beta). If beta>=1/4 the resulting beta>=g^2/16 is automatic.

## A local mass estimate for the scalar minimizer

For an interval J of length ell>0 let tau be the restriction of nu to J, of mass alpha. The convolutions nu*tau and tau*tau are positive measures dominated by nu*nu, hence have nonnegative L2 densities. The probability (nu+s tau)/(1+s alpha) is admissible on a two-sided neighborhood of s=0. Differentiate its squared L2 autoconvolution norm at zero. Since nu minimizes I, the result is

    <nu*nu, nu*tau> = c_* alpha.

Each factor on the left dominates tau*tau as a measure, hence also as an a.e. density. The latter has mass alpha^2 and is supported on an interval of length 2ell. Cauchy-Schwarz gives

    alpha^4/(2ell) <= ||tau*tau||_2^2 <= c_* alpha,
    nu(J) <= (2c_* ell)^(1/3).                                      (4)

This uses no assumed endpoint behavior, no smoothness of nu, and no bound on its signed threefold density.

Smoothing as above then gives, for each r,

    ||rho_r||_infinity <= (2c_*)^(1/3) r^(-2/3) (1-r)^(-1/3).

Indeed its density is bounded by r^(-1) times the maximum nu mass of an interval of length r/(1-r). Using this ceiling B_r in (2) yields g<=r+4 beta B_r. For g>0 take r=2g/5 (in particular 0<r<1), and rearrange to obtain the second bound in (1). For g=0 that bound is immediate. The exponent 5/3 is an improvement near saturation over the first quadratic estimate; neither estimate excludes saturation itself.

The converse estimate beta=O(sqrt(2/lambda-c_*)) is in the companion note. The gap still needed for an improved leading upper bound is an argument forbidding beta=0 at the critical density, not merely a lower bound for beta at smaller fixed densities.
