# An explicit spatial law within 39 decimal places of the signed-cap endpoint

Worker w34, Erdos 241. Let c be the infimum of the quartic Fourier energy over nonnegative probabilities on a unit interval. There is an explicit symmetric probability density f on I=[-1/2,1/2], specified by the rounded coefficients in an existing published table, such that

    ||f*f*f||_infinity < c + 1.01 * 10^(-39),
    (integral_J f)^3 <= |J| for every interval J contained in I.

Thus the continuum signed-density cap lambda(f*f*tilde(f))<=2 and the hereditary interval restriction admit lambda=2/(c+1.01*10^(-39)). This is within 7*10^(-39) of 2/c. It gives a quantitative limitation on inferring a sharper upper bound from these macroscopic constraints. It provides no lower bound of that size for the cardinality of an integer B3 set.

## Certified input and the rounded witness

Use the P=101 primal trial from Theorem 1 and Section 5.1 of Andrew Rechnitzer, *The first 128 digits of an autoconvolution inequality*, arXiv:2602.07292v1. His upper certificate is the energy of the trial (or an upper enclosure for it), and his lower certificate applies even to real, possibly signed unit-mass functions. The resulting interval has width less than 10^(-127). The coarse coefficient bounds below prove that the trial f_0 is positive. In particular, writing I_0=integral |F_0|^4 for its Fourier energy with the exp(2 pi i t x) convention, we have

    0 <= I_0 - c < 10^(-127),      0.57 < c <= I_0 < 1.                  (1)

The same c results whether one allows arbitrary compactly supported probability measures of finite energy or only densities: move the support slightly inward and convolve with a short probability kernel. The support remains within the interval and the Fourier energy converges by the dilation formula and dominated convergence.

With u=x+1/2 in (0,1), t=4u(1-u), the primal trial in equation (26) of the paper has the form

    f_0(x) = P(t)/(pi sqrt(u(1-u))),
    P(t)=sum_(j=0)^100 d_j t^j,    d_j=4^j a_j / binom(2j,j).

Each individual term before its a_j coefficient is a probability density. Appendix A prints all 101 a_j to 128 decimal places, truncated. Using the displayed decimals with an independent absolute uncertainty of 10^(-128) per entry gives the rational inequalities

    0.98<d_0<1,    sum_(j>0) |d_j| < 0.033,    sum_j j |d_j| < 0.037.    (2)

The adjacent exact-rational replay checks the entire column and the rounding bounds. This uses the 101-term primal table, distinct from the shorter illustrative Appendix B coefficients used in the preliminary floating-point probe. The article's rigorous energy certificate in (1) is an external input; the replay rechecks the elementary deductions, not the 384-digit computation of the published certificate.

Define the explicit witness f by putting the 101 printed decimal a-values over their exact rational sum, and then using the formula above. Let P_r be its polynomial. The coefficient-wise estimate and 4^j/binom(2j,j)<=2j+1 give ||P_r-P||_infinity < 2*10^(-124) on [0,1]. This also follows directly from the replay's sum of coefficient errors. As P>=0.98-0.033, we have 0<=f<=(1+3*10^(-124)) f_0. We will first apply (1) to its actual certified trial, and only then transfer the signed-density bound to the explicit rounded f.

Primary source with Theorem 1 and both appendices: https://arxiv.org/html/2602.07292v1

## Where the maximum of the triple density lies

Write h=f_0*f_0*f_0; by symmetry this equals the signed density. The lower bound in (2) and u(1-u)<=1/4 give f_0>=1/2 on I. For U=1/2-X with X distributed according to f_0 dx, the density of U on (0,1) is u^(-1/2)g(u), where

    g(u) = P(4u(1-u))/(pi sqrt(1-u)).

Its derivative is nonnegative since the sign is the sign of P+8(1-u)(1-2u)P', which is bounded below by 0.98-0.033-8*0.037>0. For 0<y<1 the density of U_1+U_2+U_3 at y is

    sqrt(y) integral_{z_i>0, z_1+z_2+z_3=1} product_i z_i^(-1/2)g(y z_i) dz_1 dz_2.

The expression increases in y. Therefore h, which is symmetric, decreases on the outer positive interval (1/2,3/2), taking y=3/2-x. Its continuous version has a maximum on the closed core I.

Here are explicit continuity bounds. Write r=min(u,1-u). From (2), f_0(x)<=r^(-1/2) and |f_0'(x)|<=2r^(-3/2) on the open interval away from the midpoint; the derivative estimate follows by differentiating P(4u(1-u))/(pi sqrt(u(1-u))) and using u(1-u)>=r/2. For frequency t>=4 split off the two endpoint strips of width 1/t, whose combined integral is at most 4/sqrt(t). Integration by parts on what remains costs no more than (2 sqrt(t)+8 sqrt(t))/(2 pi t). At t<4 use |F_0|<=1. In particular |F_0(t)|<=10 |t|^(-1/2) for t different from zero. The cube of the Fourier transform is integrable. In its inversion formula for h, estimate the difference at points distance z>0 by integrating 1000 |t|^(-3/2) min(2,2 pi |t|z) and split at 1/z. This gives

    |h(x)-h(y)| <= L sqrt(|x-y|),      L=40000.                        (3)

## A near-minimum bounds the maximum

Suppose h reaches I_0+d somewhere in the core or exceeds it, where d=10^(-39). In one direction from that point the core contains an interval J of length l=d^2/(4L^2). By (3) the potential exceeds or equals I_0+d/2 throughout J. Remove the half-density sigma=(1/2)1_J and restore its mass alpha=l/2 by adding alpha f_0. This is an admissible nonnegative probability density since f_0>=1/2. For the perturbation v=alpha f_0-sigma, the linear term of the quartic energy variation is

    4 integral h v <= -d l,

using integral h f_0=I_0. This first variation follows from Fourier expansion and Fubini; v need not be symmetric. By the triangular convolution formula ||sigma-hat||_4=24^(-1/4)l^(3/4)<=l^(3/4)/2. Therefore ||v-hat||_4<=l^(3/4), using I_0<1 and l<=1. The real quartic remainder for complex Fourier values is bounded above in absolute value by the sum of the terms with binomial coefficients 6,4,1 after removing the actual real linear term. Holder gives the total upper bound 11 l^(3/2). Thus

    I_0-c >= d l - 11 l^(3/2)
           = (1-11/(2L)) d^3/(4 L^2) > 1.5 * 10^(-127).

This contradicts (1). We conclude ||h||_infinity < I_0+10^(-39). By convolution monotonicity the explicit rounded f has cube density at most (1+3*10^(-124))^3 times that of f_0. Equations (1) and I_0<1 now give ||f*f*f||_infinity < c+1.01*10^(-39).

## Heredity and simultaneous continuum tests

For the rounded density we likewise have 1/2<=f and f<=1.04 times the arcsine density. On intervals of length l<=1/2, the greatest arcsine mass is attained at an endpoint by symmetry and monotonicity of the arcsine density on each half. Its endpoint mass equals (2/pi)arcsin(sqrt(l))<=sqrt(l/2) by the convex chord bound on arcsin over [0,1/sqrt(2)]. Thus the mass of J for f is at most 1.04 sqrt(l/2)<=l^(1/3). On 1/2<=l<=1 the density lower bound gives mass at most (1+l)/2<=l^(1/3), the last inequality following by concavity and the endpoint checks at 1/2 and 1.

The same spatial law supplies the four-label coupling described in RESEARCH_TRIMMED_PROFILE_PROBE.md and hence its complete family of one-role moment bounds. In the macroscopic 3+3 block slices of RESEARCH_CONTINUUM_BLOCK_WITNESS.md the two mixed and two pure triple capacities all follow: the mixed density is h and, because of symmetry, so is the pure density. The slice parametrization and the nonnegative marginal integrations apply to this integrable, unbounded density by Tonelli for almost every shift. Every positive thinning has triple densities bounded by those of the full law. Taking its independent product with uniform residues on any fixed finite cyclic group leaves the normalized spatial density unchanged in all residue components. These are compatibility statements for continuous measures. In particular they do not realize the B3 uniqueness of actual integer triples.
