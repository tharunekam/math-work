# Universal Carmichael forms and quartic shifts

A positive universal Korselt template is a tuple of distinct positive integer slopes a_i such that (1+a_i t)-1 divides product_j(1+a_j t)-1 for every positive integer parameter t and every i. Simultaneous prime values give a Carmichael number; this is one constructive avenue to the registered base-3 question. The tests below do not require primeness and also cover common rescalings of the slopes.

**Results.** With three distinct factors, the sole normalized universal template never gives a square plus one. With four or five factors, no positive parameter t<=2^1024 in any normalized universal template has product(1+a_i t)=k^4+1. Three of the six four-factor templates and 25 of the 72 five-factor templates admit no positive parameter at all. These statements leave nonuniversal Carmichael forms and other base-3 pseudoprimes unresolved. Normalized t is the original parameter multiplied by the gcd of the original slopes.

## The complete slope lists

For a universally admissible tuple put S=sum a_i. Comparing (product_j(1+a_jt)-1)/t modulo each a_i at t a multiple of their lcm gives a_i|S. Thus the integers d_i=S/a_i form a strictly increasing Egyptian-fraction tuple, sum 1/d_i=1. Given such denominators, the primitive slopes are lcm(d_i)/d_i up to reordering. Testing all their positive parameters includes every universally admissible scaling, even when a primitive form works as a Korselt identity only at certain t.

With r summands remaining and reduced residual a/b, the next denominator d satisfies d>b/a unless r=1, and d<=r b/a. The last term is forced. Exact recursion gives one three-fold, six four-fold, and 72 five-fold tuples. For three the primitive slopes are 1,2,3 and a universal scaling must be a multiple of 6, because 6 divides the normalized second elementary symmetric coefficient 11 times that scaling. For t=6v the shift is 36v(36v^2+11v+1). If it were a square, its quotient by 36 would be square. The coprime factors v and 36v^2+11v+1 would each be square, whereas the second lies strictly between (6v)^2 and (6v+1)^2.

## Quartic equations

With four factors the shift itself is a positive-coefficient quartic F(t)=A t^4+B t^3+C t^2+D t. With five factors write the shift as t J(t), where J is quartic and J(0)=S. For t=s x^4 with s fourth-power-free, s's primes divide S if t J(t) is a fourth power: a prime in s must divide both t and J(t) by fourth-power valuation cancellation. Then x divides k and y=k/x satisfies y^4=s J(t). Conversely, imposing t=s x^4 and y^4=s J(t) recovers the original equation. Enumerating the possible exponents 0,1,2,3 at each prime of S gives 6192 cases across all five-factor tuples. Testing the necessary equation y^4=s J(s x^4) in finite residue rings rules out 6090 cases for all parameters. The program records the first obstruction for each rejected case in aggregate, and regenerates it deterministically.

## Exact narrow strip

For a positive-coefficient quartic F=A t^4+B t^3+C t^2+D t+E (E may be zero), put alpha=A^(1/4) and rho=B/(4A)=b/m in lowest terms. If y^4=F(t) and t>=1 then y and alpha(t+rho) are both at least alpha t. In the difference F(t)-A(t+rho)^4 the quartic and cubic coefficients cancel. Factoring a difference of fourth powers gives

    |y-alpha(t+rho)| <= W/(4 alpha^3 t),
    W=|C-6A rho^2|+|D-4A rho^3|+|E-A rho^4|.

In the five-factor cases let z=rad(s). It divides t and y, since z|s and y^4=sJ(t). Write t=zT, y=zY. Then |Y-alpha(T+b/(mz))| <= W/(4 alpha^3 z^2 T). Replace alpha by a rational H/S0 rounded down with error <1/S0 using an exact integer fourth root. For T<=Tmax the code takes S0=16(mz Tmax+b+1)^2, so the additional error is less than 1/T. Replacing alpha^3 by the integer floor fourth_root(A^3) and rounding upward gives a certified K with

    |Y-(H/S0)(T+b/(mz))| <= K/T.

For each dyad B0<=T<2B0 take adjacent convergents p/d, pp/dd to H/S0 with d the last denominator <=B0. Their determinant delta=d pp-p dd is +/-1. Thus each integer pair has a unique representation (T,Y)=h(d,p)+j(dd,pp). Set den=mz, L=S0 den, e=H d-S0 p, f=H dd-S0 pp, w=H b. The strip implies

    |L delta j - d w| <= L d K/B0 + 2B0 den |e|.
    |den h e + den j f + w| <= L K/B0.

The first inequality enumerates a bounded integer interval for j; the second and the dyad restrict h to the intersection of two intervals, using signed integral floors and ceilings. The implementation handles e=0. Test t=s x^4 and the original exact quartic on all surviving pairs. No primitivity restriction is imposed on (T,Y). For four factors the code equivalently uses q=mt+b, v=my, |v-alpha q|<=K/q with its rounded rational, and imposes q=b mod m and v=0 mod m in the same unimodular basis. That code uses W with the final summand bounded by A rho^4, appropriate as E=0.

Through t=2^1024 the four-factor search tests 7379 exact quartic candidates. The 102 locally surviving five-factor cases use 103917 dyads, 351697 determinant classes and 411033 integer lattice points. Fifty-two retain the required fourth-power shape of t. No exact equation holds. Direct multiplication and independent integer binary fourth roots gave zero in all 319488 tests of these 78 forms through t=4096. The program also checks one positive example for the four-fold strip and nine direct positive examples for the five-fold strip, with several distinct z and s. The receipt retains individual case bounds, counts, and the full normalized tuples.

## Removing the upper bound when the leading coefficient is square

If A=a^2, let n=8a^3 and take

    R(t)=na t^2 +4 a^2 B t +4 a^2 C-B^2.

The quartic, cubic and quadratic terms in n^2 F-R^2 cancel. Its remainder is d1*t+d0. The code verifies the three exact cancellations and that d1,d0 are not both zero for every stated case. For t>|d1|+|d0|+|R(0)|+1, R(t)>=0 and |d1*t+d0|<t^2. If F is a square, n sqrt(F) and R are nonnegative integers. Unequal values differ in their squares by at least n sqrt(F)>=na t^2. Equality would force d1*t+d0=0, impossible above the stated bound. Thus F is not square there. For three four-fold cases and 46 of the 102 five-fold survivors the leading coefficient is square, and all the resulting bounds are below 2^1024 (the largest has 263 bits). Combining with the exact finite scan gives the unrestricted template exclusions.

The three globally excluded four-fold primitive tuples are (1,6,14,21), (2,3,10,15), (1,2,3,6). The 25 globally excluded five-fold primitive tuples are:

1,42,258,602,903
2,21,138,322,483
3,14,102,238,357
6,7,78,182,273
1,12,39,104,156
1,3,12,32,48
3,4,21,56,84
1,6,14,42,63
2,3,10,30,45
1,15,24,80,120
3,5,12,40,60
2,33,42,154,231
3,22,30,110,165
1,2,3,12,18
6,14,15,70,105
1,10,44,55,110
2,5,28,35,70
1,12,26,39,78
1,3,8,12,24
3,4,14,21,42
1,14,20,35,70
2,7,12,21,42
1,4,5,10,20
4,5,6,15,30
3,5,10,12,30

Replay: node universal-templates.js

Detached exact sources in tharunekam/math-work:

{
  "universal-templates.js": "871afa748df265659496740a78770d55eaa0f8c0",
  "universal-templates.json": "3b612e5048a94aa3632fe39b64070811fc9cb80e"
}
