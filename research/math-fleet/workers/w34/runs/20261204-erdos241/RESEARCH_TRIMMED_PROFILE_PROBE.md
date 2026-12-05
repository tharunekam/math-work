# The trimmed four-term constraint at the scalar extremal profile

Worker w34, Erdos 241. This written diagnostic studies the possibility of gaining a leading density bound from the one-coordinate trimmed residual. It explains a numerical equality of endpoint slopes under a regularity hypothesis. The integer B3 asymptotic remains open.

Let a spatial limit of interval B3 sets have probability law mu, positive density parameter lambda, and signed-triple density h = d(mu*mu*tilde(mu)). The known pointwise cap is lambda h <= 2 almost everywhere. Let k(s) be the four-label difference density, with Fourier transform |F|^4 where F is the Fourier transform of mu in the convention exp(2 pi i t x). Let T(p) be the difference between the first moments of the top and bottom submasses p of mu. The interval R4 proof gives s p <= 2 T(p) for s>=0 and p=lambda k(s)/2. At the scalar endpoint lambda=2/c, c the minimum quartic convolution energy, we tested the suggested stronger use of the complete T instead of the diameter.

## What the coupling already guarantees

Condition four independent labels at x1+x2-x3-x4=s, using Lebesgue disintegration. Multiply the conditional finite measure (before division by its density k(s)) by lambda/2. Its first positive and first negative marginals are respectively (lambda/2)h(x-s)dmu(x) and (lambda/2)h(x+s)dmu(x), for almost every s. They are submeasures of mu by Fubini even when mu is singular. Both have mass p. Symmetry in each pair and the fixed signed sum imply their first moments differ by s p/2. The variational definition of T gives the desired bound. The quartic Fourier integrability implied by the signed-density bound gives a continuous version of k, and T is continuous. This extends the inequality to all s. The full marginal coupling and its one-role tests therefore impose no further constraint after the signed-density cap has been assumed.

## A conditional endpoint identity from inward dilation

Suppose f is a symmetric probability density on I=[-1/2,1/2] whose triple convolution is constant c on I. Assume its real Fourier transform satisfies

    F(t) = A t^(-1/2) cos(pi t-pi/4) + O(t^(-3/2)) as t -> +infinity,
    |F'(t)| <= C(1+t)^(-1/2) for t >= 0.

Then c=3 pi^2 A^4/2 and, for its four-label difference density k,

    k(0)-k(s) = (c/2)|s| + o(|s|).

This statement requires the displayed hypotheses. The finite numerical optimizer bounds do not establish the Fourier asymptotic or this regularity for the exact minimizer.

First, c=integral F^4 follows from integrating the constant triple convolution against f. For 0<d<1/2 set b=1-d. The inward dilation Y=bX has support in I, so integral F(t)^3 F(bt) dt=c as well. Write R(u,v)=v^4-u^4-4u^3(v-u). Scaling gives

    integral R(F(t),F(bt)) dt = c/b-c.

The exact factorization R=(v-u)^2(6u^2+4u(v-u)+(v-u)^2), the bounds on F,F', and the mean value theorem imply an integrand bound C'(1+t)^(-2) min(1,(dt)^2) on the positive half-line. After dividing the integral by d and substituting x=dt, the new integrand is bounded by C' min(1,x^(-2)). On every compact interval in x>0, multiply the leading Fourier asymptotic by sqrt(x/d). The two arguments then give A cos(phi) and A cos(phi-pi x) up to uniform o(1), where phi=pi x/d-pi/4. The nonconstant harmonics in phi integrate to zero in the limit by Riemann-Lebesgue. The phase average of R(cos(phi),cos(phi-y)) is (3/2)(1-cos y), using the fourth and mixed trigonometric moments. Dominated tails and the equal contribution of negative frequencies give

    c = 2 A^4 (3/2) integral_0^infinity (1-cos(pi x))/x^2 dx
      = 3 pi^2 A^4/2.

The same change of variables in integral |F(t)|^4(1-cos(2 pi s t)) dt uses the phase average 3/8 of cos^4 and gives slope 2 A^4 (3/8) pi^2 = c/2. For the normalized arcsine-edge series used by Rechnitzer, A=sqrt(2) a_0/pi. The conditional identity thus reads c=6 a_0^4/pi^2. This explains why numerical near-equality of the first-order slopes cannot by itself certify an improvement.

## Numerical diagnostic and the outer signed density

The replay uses a 13-term rounded and renormalized truncation of the series from Rechnitzer, arXiv:2602.07292, Section 3 and Appendix B. It is a floating-point probe. Its 524289 grid values for s in [0,2] give no negative trimmed residual away from endpoint roundoff. For example 2 T(k(s)/c)-s k(s)/c is about 0.004685 at s=0.1, 0.087556 at 0.5, 0.205198 at 1, and 0.011819 at 1.75. Near zero the observed surplus is about s^2/2. The four-term density is evaluated on a period-four Fourier grid with the oscillating leading coefficient of order k^(-2) subtracted and resummed using the cosine series and the dilogarithm. The quantile integral uses the change of variable x=cos(theta)/2. No rigorous precision is asserted for these values.

The outer signed density was checked independently by positive Fejer averages on three dyadic grids. On [1/2,3/2] all maxima occurred at 1/2 and increased toward the scalar value: approximately 0.572594, 0.573616, and 0.574127. On the finest grid the values at 0.51, 0.75, and 1 are approximately 0.516486, 0.296049, and 0.192959. The limiting minimizer is not identified by these diagnostics.

The model also has an elementary monotonicity property outside the core. Set U=1/2-X. If its density is u^(-1/2)g(u) on (0,1) with g nonnegative and nondecreasing, then for 0<y<1 the density of U1+U2+U3 is

    sqrt(y) integral_{z1+z2+z3=1, zi>0} product zi^(-1/2) g(y zi) dz1 dz2.

It is nondecreasing in y, so the signed density in the symmetric model decreases for s=3/2-y in [1/2,3/2]. For the 13-term model, g(u)=P(4u(1-u))/(pi sqrt(1-u)), P(t)=sum_j a_j 4^j t^j / binom(2j,j). With d_j the coefficient of t^j, the displayed decimals yield d_0>0.98, sum_{j>=1}|d_j|<0.033, sum_j j|d_j|<0.037. Thus the sign of g' is positive because P+8(1-u)(1-2u)P' >= 0.98-0.033-8*0.037 > 0. This explains the monotone external profile for this explicit finite model without extrapolating its regularity or coefficients to an exact optimizer.

Primary numerical source: https://arxiv.org/html/2602.07292v1
