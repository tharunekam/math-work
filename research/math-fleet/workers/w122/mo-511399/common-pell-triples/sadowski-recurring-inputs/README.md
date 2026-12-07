# Every recurring rational abscissa on Sadowski's positive Pell family

Let \(C\) be the affine conic \(u^2=33t^2+46t+17\). For positive integers \(t,u\) on \(C\), put \(b=12t+7,\ c=12t^2+19t+8\). A fixed rational function \(x\in\mathbb Q(C)\) gives a positive integral square input for infinitely many such parameters if and only if it is one of Christopher Sadowski's five functions
\[
t,\qquad 4t+1,\qquad \frac{21t+13-3u}{2},\qquad
\frac{21t+13+3u}{2},\qquad
(16t^2+20t+5)(144t^3+276t^2+157t+24).
\]
The criterion allows the square root to be defined separately at each integer parameter. It also holds for negative \(u\) after the involution \(u\mapsto -u\), which interchanges the two displayed conjugates. The complete set of abscissae of rational sections regular on the entire affine conic consists of these five, \(0\), and \(-1\).

A sixth input at isolated parameters remains possible. The result concerns a *single fixed rational function* attaining integral square values infinitely often. The five formulas are Sadowski's published construction. [Original question](https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square)

## A bound on degrees

Use the functions \(D,N,F,G,H,P,Q\) of the adjacent group proof. The conic is the projective \(v\)-line with the two roots of \(D=8+10v-v^2\) removed; \(v=\infty\) belongs to the affine conic. The original abscissa and the monic abscissa are related by
\[
X=DGF(1+x),\qquad Y^2=X(X-P)(X-Q).
\]
The earlier specialization isomorphism gives three free generators and all four torsion points. [Complete generic group and generators](../sadowski-generic-mordell-weil/README.md)

Write \(h(f)\) for the degree of a nonconstant rational function as a map to the projective line, with height zero on constants. Put \(S=\{\infty\}\cup\{PQ(P-Q)=0\}\) over \(\overline{\mathbb Q}\). There are at most 16 places: two roots of \(D\), the roots of \(v-4,v+2\), four of \(F\), one of \(v\), two of \(G\), two of \(H\), and the roots of \(v-6,3v+4\), together with infinity.

For a regular section away from the two removed points, \(X\) has no poles outside \(S\). Exclude rational two-torsion for this paragraph. Adjoin the three square roots \(s_i^2=X-e_i\) for \(e_1=0,e_2=P,e_3=Q\). Their product already belongs to the base. The resulting cover has degree \(d\le4\) and is unramified outside \(S\). At each other place the root differences are units and at most one factor vanishes, so the square product forces even valuation. The functions \(s_i\pm s_j\) are units outside the inverse image \(S'\) of \(S\), by \((s_i+s_j)(s_i-s_j)=e_j-e_i\).

Let \(z=(s_1-s_2)/(s_1-s_3)\). Both \(z\) and \(1-z\) are units outside \(S'\). For nonconstant \(z\), Riemann–Hurwitz applied to its map to the line, using its fibers over \(0,1,\infty\), gives \(\deg(z)\le 2g-2+|S'|\). Riemann–Hurwitz for the first cover gives \(2g-2+|S'|=d(|S|-2)\). Normalize heights by \(d\), so \(h(z)\le14\). This also holds for constant \(z\). With \(r=P/Q\), the conjugate quotient \((s_1+s_2)/(s_1+s_3)=r/z\). Solving for \(s_1^2\) yields
\[
X=\frac{Q(r-z^2)^2}{4z(r-z)(1-z)}.
\]
The denominators are nonzero because the three roots are different. Consequently
\[
h(X)\le h(Q)+3h(r)+7h(z)\le 7+3\cdot6+7\cdot14=123.
\]

## A finite box in the full Mordell–Weil group

Reduce the displayed polynomial model and the three sections modulo 101. For \(X=n/d\) in lowest terms over \(\mathbb F_{101}(v)\), duplicate with
\[
A=(n^2-PQd^2)^2,\qquad B=4nd(n-Pd)(n-Qd).
\]
The homogeneous resultant is \(4^4 P^4Q^4(P-Q)^4\), of degree 92; it bounds the degree of the gcd of \(A,B\) on coprime inputs by the standard homogeneous Bézout identities. Since \(\deg PQ=15\) is odd, the two leading terms in \(n^2-PQd^2\) do not cancel. Thus
\[
4h(X)-92\le h(X(2R))\le4h(X)+30.
\]
If \(d_4\) is the degree after four doublings, the canonical height lies in \([(3d_4-92)/1536,(3d_4+30)/1536]\). For the three generators and their pair sums the exact degrees are 384, 896, 768, 768, 896, 640 in upper-triangular order. Gershgorin's lower bounds for the three Gram rows are \(280/3072,\ 1816/3072,\ 1048/3072\). In particular the reduction has rank three.

For any nonzero free word the reduced point is therefore nontorsion. Its abscissa has degree at most that of the original abscissa: reducing a primitive presentation can lower degrees and can cancel a common factor. Nonvanishing of the reduced free word rules out a generic pole throughout the characteristic-101 fiber. The upper duplication estimate gives its reduced canonical height at most \(123/2+5=133/2\). Each free coefficient \(m_i\) therefore satisfies
\[
(280/3072)m_i^2\le133/2,\qquad |m_i|\le27.
\]

## Two complete finite enumerations

There are \(4\cdot55^3=665500\) signed group words including the torsion translates. For a prime \(\ell>3\), evaluate the three section points at each \(v\in\mathbb F_\ell\) where \(DPQ(P-Q)GF\ne0\). A word attaining the identity at one good fiber and a finite point at another cannot have a regular original abscissa.

Here is why the test handles constant denominators. A regular rational function on the affine conic has a presentation \(A(v)/(cD^m)\), with integral numerator, integer \(c\), and coefficients primitive relative to \(c\); finiteness at \(v=\infty\) gives \(\deg A\le2m\). On the good open scheme over \(\mathbb Z_{(\ell)}\) the three integral monic generator points, the torsion sections and their sums are genuine sections of the smooth projective elliptic curve. If \(\ell\mid c\), the section on the special fiber has generic value \(O\). Separatedness makes it identically \(O\) on that open. If \(\ell\nmid c\), every good specialization of the abscissa is finite. The two observed values contradict both possibilities.

The first enumeration uses addition tables for each of the free generators and matches the third generator against the two-generator sum. Twenty-seven primes through 127 reduce the box to 76 signed words, or 40 up to negation. Six further primes exclude the six representatives having a coefficient outside \([-3,3]\). Exact rational-function arithmetic over \(\mathbb F_{101}(v)\) checks whether the remaining denominators have roots outside \(D=0\), and whether the original abscissa has a pole at infinity. Precisely seven finite representatives survive.

A second implementation uses short Weierstrass coordinates over the finite fields, retaining the 34 finalists independently. It checks the last condition by interpolation over \(\mathbb F_{503}\). For a regular original abscissa \(h(x)\le h(X)+h(DGF)\le131\). Since \(D\) is irreducible of degree two over \(\mathbb Q\), the reduced denominator is a power \(D^m,\ m\le65\), up to a rational constant. Thus \(D^{65}x\) must be a polynomial of degree at most 130. The verifier interpolates at 131 good parameters and checks the remaining good values. Its seven surviving words agree with the first implementation. Their triples of free coefficients and torsion indices are
\[
(0,0,0;1),\ (0,0,1;0),\ (0,1,0;0),\ (1,0,0;0),\
(1,0,0;3),\ (1,0,2;3),\ (1,1,1;3).
\]
Here the indices \(0,1,2,3\) mean \(O,(0,0),(P,0),(Q,0)\). The five displayed Sadowski functions, \(0\) and \(-1\) are seven distinct regular abscissae. The enumeration proves exhaustion.

## The quadratic cover seen by the positive integer parameters

For \(t,u>0\), write \(A=33t+23\). Then \(A^2-33u^2=-32\). Repeated inverse multiplication by \(23+4\sqrt{33}\) keeps \(u\) positive and decreases \(A>0\) until the next \(A'=23A-132u\le0\). Indeed \(u' =23u-4A>0\), and \(A'<A\) follows from \(A<\sqrt{33}\,u<6u\). A terminal positive \(A\) satisfies \(A^2\le16896\); exhaustive inspection gives \((A,u)=(1,1),(10,2),(34,6),(109,19)\). The forward step sends \(A\bmod33\) to \(23A\bmod33\). Exactly the first and third orbits attain the required residue 23. They begin with \((t,u)=(4,27),(47,274)\) and advance by the squared unit \(1057+184\sqrt{33}\).

Writing \(v=a/b\) in lowest terms, these two starts give \((a,b)=(10,1),(32,3)\). Substitution in the squared-unit recurrence gives the update
\[
(a,b)\longmapsto(43a+32b,\,4a+3b).
\]
It has determinant one and preserves \(8b^2+10ab-a^2=8\). Thus \(2D(v)=16/b^2\) on every such parameter.

The twist by \(2D\) has the simpler split roots \(0,P'=12(v-4)(v+2)F,\ Q'=8vG^2\) after a rational square scaling. Their difference is \(4DH(v-6)(3v+4)\). The full-rank Gusić–Tadić factor test at \(v=19\) covers all factors in these roots and differences. The translated specialization has roots \(0,453344408,596563380\). Two-descent leaves precisely four Selmer classes: 28 global bits and 26 independent local constraints. Good reduction orders 16 and 20 at 17 and 23 leave only the four rational two-torsion points. This proves twist rank zero and full torsion \((\mathbb Z/2)^2\) over \(\mathbb Q(v)\).

In fact adjoining \(\sqrt{2D}\) adds no rational point to the original group. For any point over that extension, subtract its Galois conjugate. The result is anti-invariant and belongs to the rational twist group under the twist isomorphism, hence is two-torsion. Its original point therefore has rational double. At \(t=100831,u=579234\) the five rational Kummer columns for the two torsion generators and the three free generators remain independent, and the covering conic has a rational point. Every section over the extension specializes there because the fiber is smooth. The rational double has even free coefficients and zero torsion part. Subtract its rational half; the remaining two-torsion point is already rational.

## Recurring rational abscissae

Suppose \(x\in\mathbb Q(C)\) gives positive integral square products for infinitely many positive integer pairs \((t,u)\). If its ordinate lies in the same field, apply Siegel's theorem to the affine graph of \((t,u,x,y)\). Any finite pole of \(x\) adds a third missing geometric point to the two poles of \(t,u\). An affine curve with at least three missing points on the smooth projective normalization has only finitely many integral points. Hence \(x\) is regular on the affine conic and is among the seven enumerated abscissae. [Siegel's theorem for affine curves, Theorem 1.1.1](https://ricerca.mat.uniroma3.it/users/aturchet/files/PhD_Thesis-Turchet.pdf#page=29)

If the ordinate is genuinely quadratic, first discard a constant nonsquare times a rational square, which cannot yield a nonzero rational square. The normalized double cover is then geometrically connected. The same theorem requires genus zero and at most two missing points, so both original points at infinity have exactly one preimage. The cover ramifies at those two points; degree-two Riemann–Hurwitz excludes any further branch point. Unique factorization in \(\mathbb Q[v]\) now writes the cubic product as \(kD(v)r(v)^2\), \(k\in\mathbb Q^\times\). At all the positive parameters \(2D(v)\) is square. A nonzero square specialization therefore forces \(k/2\) to be a rational square. This would give a rational point on the \(2D\) twist. Its rational points are two-torsion, whose products vanish, contradicting positivity. The only recurring positive abscissae are accordingly the five stated at the start.

## Reproduction

~~~sh
node verify.mjs
node verify-independent.mjs
~~~

The two program bodies passed independent cloud V8 runs. The native Node file-loading entrypoints await a native runtime.
