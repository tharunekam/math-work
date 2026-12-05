# C41: Explicit all-height cardinality bound for seven-term collisions

Scope: actual equal-LCM disjoint intervals, not all integral points of an auxiliary curve. We prove fewer than 10,710,000 possible pairs at each of the 22 necessary coefficients, hence fewer than 235,620,000 disjoint length-seven collisions in total. No terminal height or original solution follows. We also obtain an all-height gap and a uniform count at high heights for every odd length.

Prerequisites, all at immutable predecessor 8f3bc0f3bf418df544197394a3a1e06de8b7f776: FULL_SUPPORT.md (including its intermediate displayed row bound), SHIFTED_SQUARE.md, and ../all-length/INTEGER_JETS.md. For quantitative Roth we use J.-H. Evertse, On the Quantitative Subspace Theorem, author manuscript dated 18 June 2010, Section 1, Proposition 1.2 and Theorem 1.1, https://pub.math.leidenuniv.nl/~evertsejh/08-subspace.pdf (PDF page 2). Natural logarithms throughout.

## 1. A gap at every possible height

Let x=n+4, y=m+4 and F(z)=z(z²-1)(z²-4)(z²-9). Write r=b/a=F(y)/F(x)>1, a,b positive coprime, ab divides 60. The 22 ratios are primitive, alpha=r^(1/7)<2 and beta=alpha²<4. Indeed F(y)/F(x)>(y/x)^7 since each factor (1-j²/y²)/(1-j²/x²)>1 for j=1,2,3. Thus y<2x.

By FULL_SUPPORT.md any collision has x>10^1000. Its auxiliary polynomial argument gives x-c <= K W_cd^22 with K<10^745 for all 49 maximal-prime-power packets W_cd and offsets -3<=c,d<=3. Consequently W_cd^22>x/10^746, using x-c>x/2. The packets have disjoint prime bases. Set U=x²-4, V=y²-4, G=gcd(U,V) and rho=V/U=P/Q in lowest terms. The product of the four packets for offsets c,d=±2 divides G. Therefore

    Q < 10^(1492/11) x^(20/11).

By SHIFTED_SQUARE.md section 1, 1<rho<beta, 0<beta-rho<75/x^4, and rho strictly increases with x at fixed r. This monotonicity follows from the decrease in U of the shifted product ratio at fixed rho and its strict increase in rho at fixed U; also each x determines at most one y. Thus for any two distinct collisions at this r, x1<x2, we have

    1/(Q1 Q2) <= rho2-rho1 < 75/x1^4,
    x2 > x1^(6/5)/(75*10^(2984/11))^(11/20)
       > x1^(6/5)/10^151 > x1^(1049/1000).

The second inequality uses 75^11*10^2984<10^3020; the third uses x1>10^1000. This includes all heights, unlike C33's stronger but high-height gap.

If log x<=4*10^13, there can be at most 500 pairs at a fixed r: 501 pairs would force log x501>(1049/1000)^500*2000>4*10^13, since log x1>1000 log 10>2000.

## 2. High-height approximation

Suppose log x>4*10^13. Since m>=n+7=x+3, T=log m>4*10^13>100*1000^2*7^6*log 14. Apply INTEGER_JETS.md with c=1000, giving every cross gcd g_ij<m^(1/(7-4/3000)). Equality of the LCMs implies each earlier term divides the product of its seven cross gcds. For the rows x±2, the ten gcds outside the two columns y±2 have product <m^u, with u=10/(7-4/3000)=7500/5249. The product of the four remaining gcds is >U/m^u and divides 16G by the prime-by-prime two-pair lemma of SHIFTED_SQUARE.md section 3. Thus Q<16m^u. The rational height H=P<4Q<256x^u (using m<2x and u<2).

Take mu=2799/1000 and delta=mu-2=799/1000. Then 4-u*mu=7/10498>1/2000. Since 75*256^3<2^31 and log x>4*10^13, we have x^(4-u*mu)>75*256^mu. The exact bound from section 1 now gives

    0 < beta-P/Q < H^(-2-delta).

Every such rational approximation is distinct at fixed r. The algebraic height H(beta)=b^(2/7)<4, since a²Z^7-b² is primitive and irreducible: alpha is primitive of degree seven and Q(alpha)=Q(beta) by alpha=beta^4/r. Here Q in field notation means the rationals, not the reduced denominator.

## 3. Explicit quantitative Roth count

Write d=7. Evertse's Proposition 1.2 gives M=1+floor(25600 delta^(-2) log(2d)), omega=162 M²/delta and

    C=exp(3 M binom(d,2)/delta * (240 M²/delta)^M * log(36 H(beta))).

Approximants of height >=C are in at most M-1 intervals [B,B^omega), with B>=C. The locations B are not effectively specified. Our one-sided approximants allow a stronger elementary gap in rational heights than the general two-sided estimate: if H1<=H2, distinct rho1,rho2 below beta satisfy

    1/(H1 H2) <= |rho1-rho2| < H1^(-2-delta),

so H2>H1^(1+delta). In particular heights cannot tie. For 2<=H<C there are at most 1+(log log C-log log 2)/log(1+delta) approximants, and each [B,B^omega) contains at most 1+log(omega)/log(1+delta). These follow by ordering any finite set of heights and repeatedly applying the gap; they also bound infinite sets.

For numerical control use log14<66/25, giving M<106000. The inequalities

    log(1+delta)>29/50, log log 2>-1,
    log omega<29, log(63 M/delta)<16,
    log(240 M²/delta)<29, log log 144<2

give log log C<3074018. Including the at most 500 low-height pairs, the number per ratio is strictly less than

    500+1+3074019*(50/29)+(106000-1)*51
    =310488000/29 < 10710000.

Multiplication by 22 yields the claimed all-height count <235620000. These are upper bounds, not computed numbers of solutions or effective height cutoffs. The rational arithmetic and exponential inequalities are replayed in c41-roth-check.py with finite rational Taylor bounds, output c41-roth-output.json.

## 4. Uniform high-height bound at every odd length

Let k>=3 be odd, x=n+(k+1)/2, y=m+(k+1)/2 and F_k(z)=z product_(j=1)^((k-1)/2)(z²-j²). Suppose T=log m>400 k^6 log(2k). INTEGER_JETS.md implies primitive alpha=(b/a)^(1/k)<k, n>m/(2k), and g=gcd(x,y)>m^(1/(3k-2)). The bound on n follows from its section 1 since this threshold implies m>2k². In particular x>=k and m>x. Let delta_k=1/(3k-2), rho=y/x=P/Q reduced, H=P. Then H<k x^(1-delta_k).

The positive factors give alpha>rho>1. From log(alpha/rho)=(1/k) sum_j log((1-j²/y²)/(1-j²/x²)), and -log(1-t)<=2t for 0<=t<=1/4, we obtain 0<alpha-rho <= alpha log(alpha/rho)<k³/x². The ratio F_k(rho*x)/F_k(x) at fixed rho>1 is strictly decreasing in x, since each nonconstant factor is 1+(1-rho^(-2))*j²/(x²-j²); it is strictly increasing in rho for fixed x. Hence rho is strictly increasing as x increases at fixed r, and distinct collisions yield distinct rationals.

Because (2+delta_k)(1-delta_k)=2-delta_k-delta_k² and delta_k log x>6 log k (use log x>T-log(2k), delta_k>=1/(3k) and k>=3), the approximation error satisfies

    0 < alpha-rho < H^(-2-delta_k).

The algebraic height H(alpha)=b^(1/k)<k by the bound b<=k! in INTEGER_JETS.md. Evertse's Theorem 1.1 therefore gives at most

    k² + ceil(2^25*(3k-2)^3*log(2k)*log((3k-2)*log(2k)))

actual high-height collisions per necessary coefficient. The k² term bounds all small rational heights <max(H(alpha),2)<=k by counting numerator/denominator pairs. The remaining low-height region m<=(2k)^(400 k^6) is finite, without any new enumeration. This uniform bound addresses only odd k and is not a uniform terminal height or an unrestricted exclusion. It uses the actual transport condition, not a generic function-field rank.

## 5. Status

No specialized rank upper bound, finite-index certificate, effective irrationality bound, original counterexample, Lean verification or organizer acceptance. Do not interpret finiteness or the cardinality bound as a finite list of all candidate pairs. The next genuine global target is still an effective height/compatibility obstruction or specialized rank/index. No previous height scan or finite-place computation was repeated.
