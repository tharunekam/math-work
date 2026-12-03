# A descent when the smaller normalized A235334 factor is prime

Let \(u=Dk\), where \(D,k\) are positive integers and every odd prime divisor of \(D\) is \(3\bmod4\). Powers of two are allowed in \(D\), and \(D,k\) may share prime divisors. Put \(A=2u^2-1\), \(Q=2u^2+1\) and \(n=AQ\). Suppose \(A\) is prime and every positive complementary divisor pair of \(n\) has square sum. These are the hypotheses of registered H2.

**Theorem.** If \(Q\) is composite, there are positive integers \(v,z,g\), a nonzero integer \(j\), and a sign \(\varepsilon\) satisfying
\[
  k/\sqrt2<v<k,\qquad v=\varepsilon k+2Dj,\qquad
  z^2+4j^2=k^2g,\qquad g=2v^2-k^2.
\]
In addition,
\[
   g\equiv k^2\pmod{8D},\qquad
   0<g<\frac{k^2+16}{4D^2}.
\]
Consequently \(Q\) is prime in either of these domains.

1. \(k\le D\).
2. \(k\) is odd, \(D^2\ge2k\) and \(k^2+16\le68D^2\). This includes every odd \(k\le8D\) when \(D\ge16\).

These conditions allow both \(D\) and \(k\) to have arbitrarily many distinct prime factors.

## Complementary pairs and their common divisors

Primality of \(A\) excludes \(u=1\). If \(Q\) is composite, write \(Q=BC\) with \(B\) its least prime divisor. The factor-pair condition implies that \(n\) is squarefree. Thus \(3\le B<C\), and \(B,C\) are odd. The pairs \((B,AC)\), \((C,AB)\) yield positive integers \(x,y\) satisfying
\[
  x^2=B+AC,\qquad y^2=C+AB,\qquad x^2+y^2=2u^2(B+C).
\]

We have \(2D\mid x,y\). For an odd prime \(p\mid D\), divide \(x,y\) by the smaller of their common powers of \(p\), namely \(p^{\min(v_p(x),v_p(y))}\). At least one quotient is a unit. The sum of the squared quotients is also a unit, since a cancellation would make \(-1\) a square modulo \(p\equiv3\bmod4\). Indeed, a supposed square root raised to the power \(p-1\) would give \(-1\), contradicting Fermat's little theorem. Hence \(v_p(x^2+y^2)=2\min(v_p(x),v_p(y))\ge2v_p(D)\). At two, after removing the smaller common power, the sum of squares is either odd or two modulo four. Thus its valuation before normalization is at most \(2\min(v_2(x),v_2(y))+1\). Since \(B+C\) is even, its valuation is also at least \(2v_2(u)+2\). This gives the requisite extra factor of two in both roots.

From \(x^2=B-C+2u^2C\) it follows that \(2D^2\mid C-B\). Also \(Bx^2=B^2+4u^4-1\), giving \(4D^2\mid B^2-1\) and hence \(B>2D\). [Previous inert-part argument](A235334-inert-part-bound.md) · [Kernel-verified squarefreeness](A235334-squarefree.md)

## Using primality to obtain the smaller parameter

Modulo \(A\), we have \((xy)^2\equiv BC=Q\equiv2\equiv(2u)^2\). Since \(A\) is prime, it divides one of \(xy-2u,xy+2u\). Both differences with either sign are even, and \(A\) is odd. Therefore
\[
 xy=2Aw+\varepsilon2u
\]
for an integer \(w\) and a sign \(\varepsilon\).

In fact \(0<w<u\). The product of the two square equations gives
\[
 (xy)^2=Q(A-1)^2+A(B+C)^2.
\]
Since \(B,C\) are distinct odd integers at least three, \((B-1)(C-1)>4\). This is equivalent to \(B+C<A-1\). Substitution gives \((xy)^2<(Q+A)(A-1)^2=4u^2(A-1)^2\). Also \(xy\ge A\sqrt Q>2u\), since \(u\ge2\), \(A\ge7\) and \(Q>u^2\). These bounds handle both choices of sign.

Reducing \(xy/2=Aw+\varepsilon u\) modulo \(2D^2\) gives \(w\equiv\varepsilon u\bmod2D^2\), because \(2D\mid x,y\) and \(A\equiv-1\bmod2D^2\). Let \(v=w/D\). Then \(0<v<k\) and \(v=\varepsilon k+2Dj\). In particular \(j\ne0\) and \(|j|<k/D\). This already excludes \(k\le D\).

Put \(\Delta=(C-B)/2>0\). Rewriting the product identity instead as \((xy)^2=Q(A+1)^2+A(C-B)^2\), substituting \(xy=2Aw+\varepsilon2u\), and using \(A=2u^2-1\), gives
\[
 \Delta^2+(w-\varepsilon u)^2=u^2(2w^2-u^2).
\]
Strict positivity gives \(v>k/\sqrt2\). Also \(z=\Delta/D^2\) is a positive integer. Dividing the identity by \(D^4\) gives \(z^2+4j^2=k^2(2v^2-k^2)\). The congruence for \(g=2v^2-k^2\) follows by squaring \(v=\varepsilon k+2Dj\).

Finally, \(\Delta=(2u^2+1-B^2)/(2B)<u^2/B\), and \(|w-\varepsilon u|<2u\). Substituting these in the displayed square identity yields
\[
  0<g<k^2/B^2+4/D^2<(k^2+16)/(4D^2),
\]
using \(B>2D\).

## The gap between consecutive squares

Suppose \(k\) is odd and \(k^2+16\le68D^2\). Then \(v\) is odd and \(g\equiv1\bmod8\). Since \(0<g<17\), we have \(g=1\) or \(9\). Write \(g=t^2\) with \(t=1\) or \(3\). If \(D^2\ge2k\), the nonzero even integer \(4j^2\) satisfies
\[
 0<4j^2<4k^2/D^2\le2k.
\]
Being even, it is at most \(2k-2<2kt-1\). Thus \(z^2=(kt)^2-4j^2\) lies strictly between the consecutive squares \((kt-1)^2\) and \((kt)^2\). This proves the second domain. For \(D\ge16\) and \(k\le8D\), both numerical hypotheses hold.

The proof is elementary and uses no quartic classification. The arithmetic identity is a necessary condition on a smaller integer. For unrestricted \(k/D\) it permits further values of \(g\), and the sum of two squares can have nontrivial solutions at prime divisors of \(k\) congruent to one modulo four. Whether these possibilities can all be excluded remains unresolved. This is an ordinary proof of the stated structural theorem and the indicated cases of H2. It has no Lean verification. Project snapshot `1802130f1dd8e2b387fb77e9475d80218d2ddf04`. [Parent](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/statements/oeis-a235334.lean) · [Registered H2](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/oeis-a235334.R1.lean)
