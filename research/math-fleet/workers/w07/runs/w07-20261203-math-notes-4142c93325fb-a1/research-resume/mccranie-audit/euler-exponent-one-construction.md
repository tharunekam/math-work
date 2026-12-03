# Construction attempts with Euler exponent one

Throughout, n=Mq, M=m²>1 is odd, q is prime and coprime to M, and k>1
is odd. The task is to find a noncanonical solution or rule out all of
them. None of the following individual tests resolves that question.

## The exact divisor criterion

Write S=σ(M), T=S−M, C=S−1, D=M−kT and F=MC+T. The hyperperfect
equation is equivalent to qD=kC+1, hence

    D (Tq+C) = F = (M+1)S−2M.

The divisor sum is odd, T is positive and even, and gcd(M,S)=1 is
necessary. Conversely, start with such an M satisfying gcd(M,S)=1
and any positive divisor D of F satisfying

    D≤M−3T,       D≡M−T (mod 2T).

Then k=(M−D)/T is an odd integer at least three. Since D≡M modulo T
and gcd(M,T)=1, reducing (F/D)D=F modulo T gives F/D≡C modulo T.
Thus q=(F/D−C)/T is integral, and qD=kC+1 proves q>0. If q is
prime and q does not divide m, then n=Mq satisfies the original
equation by multiplicativity. These conditions are sufficient and
necessary for this branch. A noncanonical solution requires at least
two different primes in m.

This factorization does not give a companion solution by swapping
the divisors. D is odd and less than M, whereas Tq+C is greater than M
and is divisible by 4. Indeed M≡1 modulo 8, S is odd, and
F=(M+1)S−2M≡0 modulo 4. Also q≡2S−1 modulo 8 already follows
from integrality: C≡T modulo 8, so (1−kT)q≡1+kT modulo 8.
As T is even and k odd this gives q≡1+2T≡2S−1 modulo 8. Thus the
Euler congruence q≡1 modulo 4 provides no additional sieve here.

## The case D=1

Now k=(M−1)/T and q=(k+1)M−k. This is te Riele's Rule 1 applied to
an auxiliary solution in his equation (3), with the extra requirement
that M be a non-prime-power odd square. Ordinary prime-power
solutions M=p^a give k=p−1, an even integer for odd p.
[te Riele, Rules for constructing hyperperfect numbers, 1984](https://www.fq.math.ca/Scanned/22-1/teriele.pdf)

For k=2^t−1, t≥2, multiplicativity gives the exact identity

    D = 2 (2^(t−1)M) − σ(2^(t−1)M).

Thus D=1 even with k=3 requires a non-power-of-two even almost-perfect
number. The prime condition on q is additional. This puts that portion
of the construction behind a separate unresolved existence question.
[Antalan and Dris, Some New Results on Even Almost Perfect Numbers Which Are Not Powers of Two](https://arxiv.org/abs/1602.04248)

If D=1 and M has just two distinct prime factors, then M=p²r².
To check this reduction, write M=p^a r^b, p<r with even a,b≥2.
The equality M−1=k(σ(M)−M) implies p>k. Multiplication by
(p−1)(r−1) gives

    d M = k(p^(a+1)+r^(b+1)−1)−(p−1)(r−1),
    d = (k+1)(p+r−1)−pr.

The right side is positive, so d≥1 and r<(p−1)² as in the general
two-prime audit. For a≥3 the right side divided by M is at most
(p−2)(p/r²+r/p³)<1 by the convex endpoint bound in that audit.
Thus a=2. Isolating r^b gives

    r^b [kr(1+p+p²)−(k+1)p²(r−1)] = k(1+p+p²)−(r−1).

The right side is positive since r<(p−1)², and is smaller than
(r−2)(r²+r+1)<r³. Hence b=2. The resulting two-base equation still
requires an integer k=(p²r²−1)/[(1+p+p²)(1+r+r²)−p²r²]. For odd k
this requires p≡r modulo 8, since σ(M)≡1 modulo 8 and every odd
residue modulo 8 is its own inverse.

## Two failed Vieta or affine constructions

Fix a cofactor B and k in the original hyperperfect equation, and
try to append a squared prime r coprime to B. With d=(k+1)B−kσ(B)
the quadratic is

    f(r)=d r²−kσ(B)r−kσ(B)+k−1=0.

At a positive integer solution d>0 by the equation. Since f(−1)=d+k−1>0
and f(0)=−kσ(B)+k−1<0, the conjugate root is strictly between −1 and 0.
There is no second positive prime produced by this one-variable jump.

On the D=1 branch M=p²r², also fix any rational affine relation
r=cp+d with c>0, d rational. There are only finitely many integer p
for which the quotient defining k is an integer. To see this let
v=pr, u=p+r, N=v²−1 and T=v(u−1)+u²+u+1. These are polynomials
in p, with degrees four and three for N and T. At any common root,
v=1 or −1.

* If v=1 then T=u(u+2). A root u=0 would have p real since
  u=(1+c)p+d, contradicting pr=1 and p+r=0. A root u=−2 entails
  p=r=−1. This is a simple root of N since v'=−1−c there.
* If v=−1 then u²=−2. The two conjugate roots have u-sum zero.
  They are the conjugate roots of cp²+dp+1=0, so their u-sum is
  d(c−1)/c. If d=0, u²=−2 forces (1+c)²=2c, impossible. If c=1,
  u²=4pr+d² forces d²=2, impossible for rational d.

Thus the polynomial gcd of N and T has degree at most one and T
does not divide N. Polynomial division expresses N/T as a rational
linear polynomial plus a nonzero proper rational function tending to
zero. At integer p the linear polynomial has a common fixed denominator.
For sufficiently large p the nonzero remainder is closer to zero than
the spacing of that lattice, so N/T cannot be an integer.

## Extending the canonical linear prime formulas

The canonical construction has p+1 and q−1 proportional. Consider
the three-prime attempt

    p=t−1,    r=bt−1,    q=ct+1,

with fixed positive rational b,c. This covers p=A x−1, r=B x−1,
q=C x+1 after rescaling. There are only finitely many integer t
yielding an integral multiplier k for n=p²r²q when the three bases
are distinct primes. This statement concerns the overall hyperperfect
equation, with any D.

Use the formal polynomials N=p²r²q−1 and
V=(p²+p+1)(r²+r+1)(q+1)−p²r²q−1. Their degrees are five and
four. Infinitely many integral quotients N(t)/V(t) at integer t
would force a polynomial identity N=(Kt+L)V by the same bounded-
denominator argument. At t=0 the polynomial V vanishes at least
twice, whereas the linear coefficient of N is c−2(1+b).
Therefore c=2(1+b). The degree-five and degree-two coefficients then
determine

    K=2b(b+1)/[(b+2)(2b+1)],
    L=−(3b²+4b+3)/(3b²+2b+3).

The cubic coefficient of N−(Kt+L)V is

    4(b+1){3(b⁶+1)+5(b⁵+b)+2(b⁴+b²)−7b³}
    /[(b+2)(2b+1)(3b²+2b+3)].

It is positive. By the arithmetic-geometric mean inequality the
quantity in braces is at least 13b³. This contradicts the required
identity. Individual tuples, varying slope ratios and unrestricted
affine intercepts are outside the conclusion.

No range scans were used. No noncanonical n, uniform exclusion of
unbounded M, or proof of the original conjecture resulted.
