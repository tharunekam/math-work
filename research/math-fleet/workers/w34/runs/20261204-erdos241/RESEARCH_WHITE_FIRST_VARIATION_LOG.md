# The first-variation coefficient in the finite White bound

Let A be any integer B3 subset of [1,N] of size m. In the notation of RESEARCH_MODULAR_SQUARE_ROOT_LOG_RATE.md, c is the minimum of the quartic Fourier energy among probabilities on I=[-1/2,1/2]. For any such sets as N tends to infinity,

    limsup [m-(2N/c)^(1/3)] / log N <= (2/(9c)) sqrt(c/(2 pi)).        (1)

This is a second-order estimate for the White leading constant, not a bound of one for the leading cube density. This note sharpens the earlier Bernoulli-jitter calculation in RESEARCH_WHITE_LOG_COEFFICIENT.md by using first variation of the energy. It also determines the best Mellin constant available from the particular characteristic-function estimate used here.

## Endpoint jitter tested against first variation

A minimizer gamma exists, as in the square-root rate manuscript. Put G=gamma-hat with Fourier phase e^(-2 pi i t x), and let c=integral |G|^4. Fix h>0 and z=h/(1+h). For X with law gamma and independent Y uniform on the two points -1/2,1/2, the law nu_h of (X+hY)/(1+h) is supported on I. Its Fourier transform is G((1-z)t) cos(pi z t). The scalar first variation gives

    c <= Re integral |G(t)|^2 conj(G(t)) G((1-z)t) cos(pi z t) dt.

Indeed the segment (1-e)gamma+e nu_h, 0<=e<=1, consists of competitors. Its fourth-power energy is a quartic polynomial in e, with all coefficients finite by Holder; its derivative at zero is nonnegative. Thus the first-variation integral above is valid even for a singular minimizing probability.

Use its absolute majorant and 4a^3 b<=3a^4+b^4 for a,b>=0. Write W(u)=1-|cos(pi u)| and L(s)=integral |G(t)|^4 W(st)dt. Changing variable x=(1-z)t only in the fourth power of the contracted G gives the exact estimate

    3 L(h/(1+h)) + (1+h)L(h) <= c h.                                    (2)

There is no discarded mixed term with uncontrolled sign. Both losses in (2) are nonnegative.

## Mellin coefficient

The mass of W(u)/u^2 over u>0 equals pi. One direct calculation periodizes the nonnegative, locally integrable expression, using W=1-|cos(pi u)| of period one. The classical partial fraction identity sum_(n in Z)(u+n)^(-2)=pi^2/sin^2(pi u), for noninteger u, gives

    integral_(0,infty) W(u)/u^2 du
      = (pi^2/2) integral_0^1 [1+|cos(pi u)|]^(-1) du = pi.

The last elementary integral is twice the one over [0,1/2], evaluated by tan(pi u/2). Alternatively the same value follows from Abel summation of the cosine series of |cos(pi u)| and integral_0^infty (1-cos(2 pi y u))/u^2 du=pi^2 |y|.

Integrate (2) for h in [1/T,1] against dh/h^2. With s=h/(1+h), dh/h^2=ds/s^2 exactly. Positivity and inclusion of [1/T,1/2] in both scale ranges imply, for T>=2,

    4 integral_(1/T)^(1/2) L(s) ds/s^2 <= c log T.                      (3)

For fixed B>2, frequencies 2B<=|t|<=T/B contribute at least
|t| C_B to the scale integral, where C_B=integral_(1/B)^B W(u)/u^2 du. Tonelli applies by positivity. Cauchy--Schwarz on both sides of zero therefore yields

    [integral_(2B<=|t|<=T/B) |G(t)|^2 dt]^2
        <= 2 log(T/(2B^2)) c log(T)/(4 C_B).

The dyadic tail bound integral_(|t|>=r)|G|^4<=2c/r (r>=1) gives a bounded square-spectrum mass on each dyadic annulus. For fixed B the missing pieces through |t|<=T have mass O(log(2B)), uniformly as T grows. Let T tend to infinity first, then B to infinity, to obtain

    limsup integral_(|t|<=T) |G|^2 / log T <= sqrt(c/(2 pi)).
    
The same upper bound holds for K(h)=integral |G(t)|^2 sinc(pi h t)^2 dt divided by log(1/h) as h decreases to zero, since the part |t|>1/h is uniformly O(1) by a geometric dyadic sum. This is an upper bound, and it does not posit an asymptotic profile for G.

## Finite cardinality and its coefficient

In the q=1 case of equations (4)--(7) in RESEARCH_MODULAR_SQUARE_ROOT_LOG_RATE.md, use |u+v|^2<=(1+epsilon)|u|^2+(1+1/epsilon)|v|^2. With H an integer, L=N-1+H and h=H/L, completing the square in the square root of the nonnegative fourth-power energy defect gives

    c m^3 <= 2L+2m(m-1)(1+epsilon)K(h)
                   +2(m-1)^2/(m h) (1+1/epsilon)^2.

It suffices to consider m>=(2N/c)^(1/3), where the existing finite upper estimate gives m~(2N/c)^(1/3). Choose epsilon=(log N)^(-1/4), H=ceil(sqrt(Nm)(log N)^(1/4)). The window cost 2H and the last error are O(N^(2/3)(log N)^(1/4)); log(1/h)~(log N)/3. Subtract 2N and factor the cube difference; its positive divisor is asymptotic to 3c m^2. This gives (1). Taking c approximately 0.57464 for orientation gives coefficient approximately 0.117; formula (1) uses the exact scalar c.

## Optimality of the independent-jitter majorant

For any independent jitter law sigma supported on I, the same pointwise absolute-value and Young argument replaces W by W_sigma(u)=1-|sigma-hat(u)|. Among all such laws, integral_0^infty W_sigma(u)/u^2 du is at most pi. This optimum concerns the present majorization. Let s(u)=sgn cos(pi u), extended arbitrarily at its zeros, and define

    V(x)=integral_0^infty [1-s(u)cos(2 pi x u)]/u^2 du.

Then W_sigma(u)<=1-s(u)Re sigma-hat(u), so its Mellin mass is bounded by integral V(x) d sigma(x), by nonnegative integration. We show that V is constant on I. The Abel-regularized Fourier series s_r of the two-periodic sign function has only modes at frequencies +/-1/2,+/-3/2,...; its coefficients are absolutely summable for r<1, |s_r|<=1 by Poisson averaging, and s_r tends to s at its continuity points. For real y with |y|>=1/2 and x in I,

    integral_0^infty cos(2 pi y u)[1-cos(2 pi x u)]/u^2 du
       = pi^2[(|y+x|+|y-x|)/2-|y|]=0.

Termwise integration for each r is justified by integrability of (1-cos(2 pi x u))/u^2. Dominated convergence then yields V(x)-V(0)=0. Since V(1/2)=integral W(u)/u^2 du=pi, the assertion follows. Symmetric endpoint jitter attains the maximum exactly. A different method controlling phases, spatial dependence or the mixed first variation can in principle furnish a further refinement.
