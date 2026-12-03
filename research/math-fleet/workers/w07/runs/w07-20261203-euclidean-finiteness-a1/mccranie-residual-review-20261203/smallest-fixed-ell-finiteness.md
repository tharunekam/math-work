# A finite, effective domain at each fixed pair remainder

Let n=q⁹p⁴r² satisfy kσ(n)=(k+1)n+k−1 for odd k≥3 and primes
q<p<r. Set h=q−k−1, A=(k+1)(q−1) and L=hp−A. Fix a positive
integer L. **Only finitely many solutions have this remainder, and
there is an explicit finite domain containing all of them.**

The [existing reduction](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/smallest-four-two-remainder.md)
gives q≥1024 and either r²<3q²p or r>q². The former branch satisfies
q³<108L². For the latter define positive integers

    M = 300L³,
    U = 125L[M(L+2)+L²(L+21)],
    V = 4(2L+3)+2L+1+L²+LM,
    W = LV+(3+6L+2L²)U.

Then **q²≤(2M³W)⁵**. For either branch the established estimates
k<q, p<2q² and r<q²p bound all the remaining inputs. The bound is
large and no enumeration up to it is asserted. In particular, L must
tend to infinity along every sequence of distinct solutions in this
order and exponent pattern.

## The small-r branch

Put B=kq. The established expansion and g<r give
0<d−Br/p⁴−Bp/r²<1/p³, where d=A(p−1)−Lr. Using r<q²p,
B<q² and r>p>q yields d<2q+1. Since A>q²/5 and q≥1024,

    Lr=A(p−1)−d>q²(p−1)/5−2q−1>q²p/6.

Combining this with r²<3q²p proves L²>q²p/108>q³/108.

## Why bounded L is impossible at infinity in the large-r branch

Use the [Euclidean-chain lemma](smallest-large-euclidean-chain.md).
In that notation 0<E<L, g/r<18q⁻²ᐟ⁵, 0<G−BF/r²<g/r, and
Lr>(9/10)hp², where F=1+p+⋯+p⁴. Write

    z=h/p,    t=r/p³,    D=d/p,    a=A/p²,    b=B/p².

Since hp>A>q²/5 and pr<4q⁴, we have p²<(200/9)Lq²<25Lq².
Consequently

    1/(125L)<z<1/2,             (9/10)z<Lt<z.                 (1)

In particular 0<G<2L²/z+1<M, using F<(5/4)p⁴ and B<hp.
Consider a hypothetical sequence with fixed L and q→∞. By taking a
subsequence, z tends to a positive limit x≤1/2 and G,E are fixed
integers. Now a,b→x, Lt→x, and the nearest-integer estimate
|Ld−AB(p−1)/p⁴|<1/20 implies LD→x². From G−BF/r²→0 we get
Gx=L². Thus x is rational. Meanwhile the exact Euclidean identity
divided by p² is

    E(1−1/p)=(3+1/p)LD+zD+(2−1/p)Lz−(L²+LG)/p².             (2)

It gives E=3x²+x³/L+2Lx. This makes x a root of the monic integer
polynomial

    P(X)=X³+3LX²+2L²X−LE.

A rational root of a monic integer polynomial is an integer, which
contradicts 0<x≤1/2. The following estimates turn the contradiction
into the finite q-bound stated above.

## An explicit cutoff

Set ε=q⁻²ᐟ⁵, so 1/p<ε. Because a=z−L/p², b=z−z/p−L/p²,
Lt=a(1−1/p)−d/p³ and d<p, we have

    0<z−Lt<(L+2)/p,          |bF/p⁴−z|<(L+3)/p.

For the second estimate use F/p⁴−1<2/p. As t<1,
|Gt²−z|<(L+3)/p+18ε follows from the bound on G−BF/r².
Since z+Lt<1, multiplication by L² and comparison of z² with
(Lt)² yield

    |Gz²−L²z| < [M(L+2)+L²(L+21)]ε.

Write x₀=L²/G. Dividing by Gz>1/(125L) gives |z−x₀|<Uε.
From the nearest-integer estimate,

    |LD−z²| ≤ 1/(20p)+|ab(1−1/p)−z²| < (2L+3)/p,
    0<LD<z²+1/(20p)<1.

Indeed |a−z|≤L/p, |b−z|≤(L+1)/p and 0<a,b,z<1. Subtract
3z²+z³/L+2Lz from both sides of (2), moving E/p to the right.
The absolute error is at most

    (3+z/L)|LD−z²|+(E+LD+Lz)/p+(L²+LG)/p² < V/p.

Hence |P(z)|<LV/p. Suppose that q²>(2M³W)⁵, equivalently
ε<1/(2M³W). Then Uε<1/2, so 0<x₀<1. On [0,1] the derivative
of P is at most 3+6L+2L². It follows that

    |P(x₀)| < [LV+(3+6L+2L²)U]ε = Wε < 1/(2M³).

But x₀=L²/G is rational with denominator at most G<M, and P is
monic integral. It is nonzero at every nonintegral rational value.
Thus G³P(x₀) is a nonzero integer, giving |P(x₀)|≥1/G³>1/M³.
This contradiction proves the explicit cutoff. [Symbolic checks](check_smallest_fixed_ell.py)

The cutoff depends on L. The argument leaves open both size branches
when L grows with q, and does not prove McCranie's original conjecture.
