# Subfield concentration and the size of a parabola prefix

Let \(p\) be odd, \(K\) a field of characteristic \(p\), and \(\Gamma=\{(x,x^2):x\in K\}\). The parabola is Sidon in the additive group of \(K^2\). A nonzero difference \((x-y,x^2-y^2)\) determines \(x-y\) and \(x+y\), hence its ordered endpoints. This is the standard finite-field construction, and the same proof works over an infinite field. [Cilleruelo, *Combinatorial problems in finite fields and Sidon sets*](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/finite%20fields.pdf)

## A bound for arbitrary linear prefix spaces

Take a finite subfield \(E\subset K\) of cardinality \(Q=p^r\). The coset \(E^2\) contains exactly \(Q\) parabola points. Every other coset of \(E^2\) contains at most one. Indeed, if two distinct parabola points of parameters \(x,y\) belong to the same coset, then \(x-y\in E^\times\) and \(x^2-y^2\in E\). Thus \(x+y\in E\), and both points belong to \(E^2\).

More generally, fix \(a\in K\) and \(u\in K^\times\). The affine map
\[
 (x,y)\longmapsto (a+ux,\ a^2+2au x+u^2y)
\]
preserves the parabola and takes \(E^2\) to a coset \(C\) of an additive subspace \(D\) of size \(Q^2\). Precisely the \(Q\) parameters in \(a+uE\) give the parabola points in \(C\), and every other coset of \(D\) contains at most one parabola point.

Let \(H\) be a finite affine subspace of \(K^2\) with direction space \(V\). Suppose it contains \(s\ge1\) parabola marks from \(C\); the marks can be arbitrarily selected. The \(s(s-1)\) nonzero ordered differences are distinct and lie in \(V\cap D\). Including zero gives \(J=|V\cap D|\ge1+s(s-1)\). Precisely \(|V|/J\) cosets of \(D\) meet \(H\), one of which is \(C\). Therefore
\[
 |H\cap\Gamma|\ \le\ Q+\frac{|H|}{J}-1
 \ \le\ Q+\frac{|H|}{1+s(s-1)}-1.                       \tag{1}
\]
This controls all parabola points from the ambient field, including points whose parameters belong to later extensions.

For example, let \(H_m\) be a nested flag of dimension \(m\) over \(\mathbb F_p\), and suppose a member contains \(s\ge2\) marks from \(C\). Put \(D_s=1+s(s-1)\). If that member has index at most \(m=\lceil\log_p(QD_s)\rceil\), (1) gives \(|H_m\cap\Gamma|\le(p+1)Q\). For fixed \(p,c,\kappa>0\), a uniform lower bound \(\kappa p^{m/2}/m^c\) on all sufficiently large prefixes would consequently require
\[
 s\ \ll_{p,c,\kappa}\ Q^{1/2}(\log Q)^c .
\]
Here \(s\le Q\), so \(m=O_p(\log Q)\).

In particular, if \(s\ge Q/r^b\) marks from an affine subfield are present by index \(3r\), then \(|H_{3r}\cap\Gamma|=O_b(Qr^{2b})\). This is polynomially smaller in \(Q\) than \(p^{3r/2}/r^c\) for every fixed \(b,c\). The result holds for arbitrary joint linear changes of the two coordinates. It covers a scheme that captures most subfield parameters early even if it selects a smaller subset for its eventual witness.

## Exact counts in a quadratic extension

Take a quadratic extension containing \(v\) with \(v^2\in E\) nonsquare. For \(\mathbb F_p\)-linear subspaces \(U,W\subset E\) of dimensions \(t,s\), let
\[
 H=(E+vU)\times(E+vW).
\]
This space has dimension \(m=2r+t+s\), and its exact count is
\[
 |H\cap\Gamma|=p^r+(p^t-1)p^s.                         \tag{2}
\]
Indeed \(x=b+vd\) has square \(b^2+v^2d^2+2vbd\). For \(d=0\) there are \(p^r\) choices for \(b\). For every \(d\in U\setminus\{0\}\), there are precisely \(|W|\) choices because multiplication by \(2d\) permutes \(E\).

Apply (2) in the tower of fields of dimensions \(1,2,4,8,\ldots\) over \(\mathbb F_p\). Each stage runs an ordinary flag from \(E^2\) to the square of its quadratic extension. Increase \(t\) or \(s\) one dimension at a time along nested subspaces, and increase \(t\) first. At every sufficiently large index \(m\), this gives at least \((1-1/p)p^{m/3}\) parabola points. For \(m\le3r\) use the first term of (2); for \(m\ge3r\) use \((p^t-1)p^s\ge(1-1/p)p^{m-2r}\). The complete-subfield endpoints have exactly \(p^{m/2}\) points, while \(m=3r\) has between \(p^r\) and \(2p^r\). Thus one explicit nested algebraic model simultaneously attains a cube-root floor and square-root peaks and has sharp cube-root valleys.

## Integer encoding and scope

For an injective linear labeling into finitely supported \(\mathbb F_p\)-digit strings, interpret coordinates as digits \(0,\ldots,p-1\) in an integer base \(B\ge p\). A positive integer below \(B^m\) uses at most its first \(m\) digits. The inverse image of that coordinate subspace has size at most \(p^m\); (1) applies verbatim with this upper bound. In particular the estimate at \(3r\) survives in an integer encoding that positions the indicated subfield marks by that prefix. For the explicit positive construction above, taking \(B=2p-1\) makes pair sums carry-free and transfers Sidonicity to the integers. Its floor and peak exponents measured in \(B^m\) acquire the factor \(\log_B p\). Omitting the zero mark changes counts by at most one.

If an additive projection of the **entire** parabola into an elementary abelian group is injective on its marks and preserves Sidonicity there, it is in fact injective on \(K^2\). For \(d\ne0\) every \((d,w)\) is the difference of two parabola points, using \(x-y=d\) and \(x+y=w/d\). For \(w\ne0\), choose \(z,h\in K\) with \(2(z^2-h^2)=w\) by prescribing \(z-h=1\), \(z+h=w/2\). Then \((0,w)\) is the difference of the pair sums from parameters \(z,-z\) and \(h,-h\). Neither type of vector can enter the kernel. A nonlinear encoding, a projection designed only for a sparse selection, or a flag avoiding early affine-subfield concentrations need a separate analysis. In particular this bound does not disprove Erdős 1191(ii) or its within-block packing reduction.

## Finite verification

`python3 ParabolaPrefixes.py` checks all 12 affine copies of \(\mathbb F_3\) in \(\mathbb F_9\), all 2,452 affine subspaces of the four-dimensional ambient space \(\mathbb F_9^2\), and all 6,696 cases in which a prefix contains a parabola mark in the distinguished coset. It separately enumerates every coset outside each distinguished plane, and verifies all 36 choices of \(U,W\subset\mathbb F_9\) for the exact formula in \(\mathbb F_{81}\).
