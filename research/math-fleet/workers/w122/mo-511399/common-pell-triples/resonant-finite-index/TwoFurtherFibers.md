# Two further complete fibers of the resonant square-height family

The following table lists every positive integer \(x\) for which \((1+ax)(1+bx)(1+cx)\) is a square.

| \(T\) | \((a,b,c)\) | All positive inputs |
|---|---|---|
| 143 | (2272, 4039, 5336894980519) | 9, 145392, 581576, 3074009226895200 |
| 467 | (24232, 43079, 6475602451801519) | 9, 1550832, 6203336, 3729942202032916320 |

Both fibers have rational rank three. The argument bounds the index of three explicit independent points by lattice packing. This permits real logarithm reduction with generators of an unspecified finite index.

## Rational and local data

Put \(Z=abcx+bc,\ p=(b-a)c,\ q=b(c-a)\) and \(Y=abc\,y\). The monic curve is \(Y^2=Z(Z-p)(Z-q)\). Both models have \(0<p<q<10^{21}\) and \(q/(q-p)<2\). Three independent points \(G_i\) come from \(x=0,9,145392\) and \(x=0,9,1550832\), respectively, with positive ordinate. The existing rank certificate gives upper rank three by complete local 2-descent and independence of these points modulo three. At \(T=143\), good reductions at 11 and 23 have orders 12 and 32. At \(T=467\), good reductions at 17 and 19 have orders 24 and 28. Good reduction at these odd primes injects rational torsion prime to the residue characteristic. Neither of the two residue characteristics divides the order at the other prime. Hence rational torsion in both cases has order four and consists of the three roots and the identity. None gives a positive input.

The earlier balanced Pell enumeration found exactly the four entries in each row through \(10^{1000}\) and \(10^{10000}\), respectively. Its reduction covers every admissible square class. The rank-verification script in the earlier archive omitted the name of the lower-bound function from its declaration. This commit restores that name. A fresh run of all twelve rank records reproduced the archived JSON exactly. [Earlier certificate and bounded-enumeration argument](../ResonantSpecializedFibers.md)

## Finite index and the height comparison

Use the canonical height convention \(\widehat h(P)=\lim h(Z(2^kP))/(2\cdot4^k)\). For \(Z=X/W\) the two homogeneous duplication polynomials are \((X^2-pqW^2)^2\) and \(4XW(X-pW)(X-qW)\). An upper bound on both coefficient sums is \(U=(1+pq)^2+4(1+p)(1+q)<10^{86}\). Telescoping gives
\[
\widehat h(P)\le \tfrac12 h(Z(P))+\tfrac16\log U < \tfrac12 h(Z(P))+34 .
\]
This applies immediately to each generator since its integral coordinate is below \(10^{82}\), giving \(\widehat h(G_i)<200\).

The discriminant of the displayed integral model is \(\Delta_0=16p^2q^2(q-p)^2<10^{130}\). Its valuations include 8 at 3 for \(T=143\), and 16 at 2 for \(T=467\). Since minimal discriminants differ by a twelfth power, each curve has bad reduction. In particular its conductor and the absolute minimal discriminant are both at least 2. Its Szpiro ratio satisfies \(\sigma\le130\log 10/\log 2<500\). Petsche's Theorem 2 over \(\mathbb Q\) now gives every nontorsion point a canonical height exceeding
\[
\mu=10^{-35},
\quad\text{since}\quad
\frac{\log 2}{10^{15}500^6\log^2(104613\cdot500^2)}>10^{-35}.
\]
[Clayton Petsche, Theorem 2](https://nyjm.albany.edu/j/2006/12-16p.pdf#page=3)

Let \(\Lambda\) be the free Mordell–Weil lattice and \(\Gamma=\sum\mathbb ZG_i\). Distinct cosets of \(\Gamma\) in \(\Lambda\) have representatives in a parallelepiped contained in a ball of radius \(3\sqrt{200}\). Balls of radius \(\sqrt\mu/2\) at these representatives have disjoint interiors. Volume comparison bounds the index \(b=[\Lambda:\Gamma]\le(1+6\sqrt{200/\mu})^3<10^{60}\). We use \(b<10^{62}\) in the numerical bounds. The ball of the same radius embeds, up to its boundary, in the flat torus of \(\Gamma\). Thus the determinant of its canonical Gram matrix exceeds \(\mu^3/16\), and its largest eigenvalue is below the trace bound 600. Its smallest eigenvalue exceeds \(10^{-113}\).

For any point \(P\) representing a positive integral input there are integers \(w_i\) and a two-torsion point \(D\) such that \(bP=\sum w_iG_i+D\). If \(M=\max|w_i|\), torsion vanishes from the height and
\[
 10^{-237} M^2 < \widehat h(P) \le \tfrac12\log Z+34.
\]
Here \(M\ge1\) since the rational torsion has already been accounted for.

## Initial coefficient bound

Suppose \(x>10^{1000}\), which implies \(Z>2q\). With the differential \(dZ/(2Y)\), the small real logarithm has absolute value
\(\ell(P)=R_F(Z,Z-p,Z-q)\le1/\sqrt{Z-q}\).
The real period is \(\omega=2R_F(q,0,q-p)\), and the certificate verifies \(\omega>10^{-13}\). Let \(\theta_i\) be the signed real logarithms of \(2G_i\) divided by \(\omega\), chosen with absolute value at most \(1/2\). The group relation supplies
\[
  \sum w_i\theta_i+k=\pm2b\ell(P)/\omega.
\]
With David's differential \(dZ/Y\), the corresponding nonzero linear form has absolute value \(4b\ell(P)\). The period coefficient satisfies \(|k|\le3M\), since the right side in normalized units is less than one.

In the Stroeker–Tzanakis appendix choose \(r=3,\mathcal E=e,t=1,A_i=1000\), including the period. Translating by \((p+q)/3\) gives short coefficients
\(a'=pq-(p+q)^2/3\) and \(b'=(p+q)pq/3-2(p+q)^3/27\).
The model parameter heights of \(a',b'\) and the height of \(j=256(p^2-pq+q^2)^3/[p^2q^2(q-p)^2]\) are below 400, including the fixed factors 4 and 16 of the appendix normalization. The heights of the doubles are below 800. The period area term for the real period and the three real logs is bounded by \(3\pi(q/(q-p))^{1/4}<12\), using the arithmetic-geometric mean formula for the two periods. These inequalities justify every \(A_i\) and the choice \(\mathcal E=e\). The appendix gives \(c_4=2.9\cdot10^{30}4^{32}5^{80.3}1000^4<10^{120}\). [Explicit form of David's theorem](https://users.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf#page=19)

For \(M\ge10^{550}\), \(B=4M\) satisfies \(B\ge e^{1000}\). David's theorem bounds minus the logarithm of the form by
\(10^{120}(\log B+1)(\log\log B+401)^5\).
The preceding upper bound on the form and lower bound on \(\log Z\) give
\(10^{-237}M^2-200<10^{120}(\log B+1)(\log\log B+401)^5\).
The right side is less than \(2\cdot10^{120}M^{0.6}\) throughout the stated range. This contradiction gives \(M<10^{550}\).

## Certified distance reductions

The verifier encloses each of the three normalized angles and the period using 2,310 decimal places in outward-rounded Carlson duplication and Taylor arithmetic. At each pair \(H,C\) below it obtains the exact integers \(\lfloor C|\theta_i|\rfloor\). Four generating rows have first three columns the standard directions and zero, and last column the three rounded coefficients and \(C\). Integer basis changes preserve determinant \(\pm1\). Every exact leading Gram determinant exceeds the preceding one times \(19H^2\), including the first with predecessor 1. Hence every nonzero lattice vector has squared norm greater than \(19H^2\) by its last nonzero Gram–Schmidt component. For \(\max |w_i|\le H\), a distance at most \(H/C\) from the integers would give a vector with squared norm at most \((3+4^2)H^2\), after at most \(3H\) rounding error. Sign choices of the three angles are absorbed in the integer coefficients. Consequently
\[
 Z<q+(2\cdot10^{62}\cdot10^{13} C/H)^2 .
\]

| Coefficient ceiling \(H\) | Integer scale \(C\) | Upper bound on \(Z\) on both fibers |
|---|---|---|
| \(10^{550}\) | \(10^{2225}\) | \(10^{3501}\) |
| \(10^{123}\) | \(10^{510}\) | \(10^{925}\) |

The first bound and the height inequality imply \(M^2<10^{237}(3501\log 10/2+34)<10^{241}\), which permits the second reduction. The second puts \(x<Z<10^{925}\), within both independently enumerated ranges. This proves both lists.

The W122 team supplied the resonant construction, the Pell enumeration machinery and the real-logarithm verifier for arbitrary rank. W100 derived the finite-index reduction, checked the two concrete rational ranks and ran the two 2,310-place certificates. The four inputs on each fiber come from the previously recorded construction. The archive includes all rounded weights, integer transformations, determinant checks and interval endpoints.
