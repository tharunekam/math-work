# Doubled-frequency identities for a B3 set

Date: 2026-12-04  
Worker: w34 / Erdos241.erdos_241  
Status: exact written identities. The finite doubled-value core is submitted separately as W34DoubleSigned.lean for checking; the Fourier identities are not claimed Lean-formalized here. No density improvement or novelty is asserted.

## 1. Spatial definitions

Let A be a finite B3 set in an abelian group G, with repetitions allowed in three-element multisets, and let m=|A|. The empty case is immediate; take m>=1 below.

Write a=1_A, tilde(f)(x)=f(-x), and use unnormalized spatial convolution
\[
 (f*g)(x)=\sum_y f(y)g(x-y).
\]
Define
\[
 g=a*a*\widetilde a,\qquad
 j=1_{2\cdot A}*\widetilde a,
 \qquad 2\cdot A=\{2u:u\in A\}.
\]
Thus g(x) counts ordered representations x=u+v-w, while j(x) counts pairs (u,v) with x=2u-v. Doubling is injective on A by B3, so the displayed indicator of 2 dot A has the intended multiplicity one.

## 2. The doubled-value map is injective

Suppose
\[
 2u-v=2r-s,\qquad u,v,r,s\in A.
\]
Then 2u+s=2r+v. B3 gives equality of the multisets {u,u,s} and {r,r,v}. If u!=r, the left side contains u at least twice, whereas the right side contains u at most once. Thus u=r, and cancellation gives v=s.

Consequently j is a Boolean indicator:
\[
 j=1_J,\quad J=\{2u-v:u,v\in A\},\quad |J|=m^2.
\]
The diagonal gives A subset J.

If u!=v, the value 2u-v is outside A. Otherwise a member y in A with 2u-v=y would yield the B3/B2 equality {u,u}={y,v}, forcing v=u. At such an outside point, signed-triple uniqueness says every ordered representation has positive multiset {u,u} and negative entry v. Thus
\[
 g(2u-v)=1\quad(u\ne v).
\]

More generally, outside A there is at most one unordered positive pair and one negative entry. Its ordered multiplicity is one when the positives repeat, and two otherwise. Therefore:

- On A: g=2m-1 and j=1.
- On J\A: g=1 and j=1.
- Off J: g is0 or2 and j=0.

No assumption that doubling is injective on all of G is needed. Its injectivity on the relevant representations follows from B3.

## 3. Pointwise identities

The preceding cases give the exact identities
\[
 a^2=a,\qquad aj=a,\qquad j^2=j,
\]
\[
 ag=(2m-1)a,
\]
\[
 gj=j+(2m-2)a,
\]
and
\[
 \boxed{g^2=2g-j+4(m-1)^2a.}
\]
For example, on A the right-hand side of the boxed identity is
2(2m-1)-1+4(m-1)^2=(2m-1)^2. Off A it reduces to the two outside cases above.

These are simultaneous constraints on every spatial fiber. They retain the repeated-positive subimage J, rather than only the cap g<=2 outside A.

## 4. Finite-group Fourier normalization

Assume now that G is finite of order M. For a character chi, define
\[
 \widehat f(\chi)=\sum_{x\in G}f(x)\overline{\chi(x)}.
\]
On the dual group use normalized convolution
\[
 (U\star V)(\chi)
 =\frac1M\sum_{\psi}U(\psi)V(\chi\psi^{-1}).
\]
Thus the Fourier transform of a spatial pointwise product is star convolution, while the transform of unnormalized spatial convolution is pointwise multiplication.

In additive character notation write
\[
 F(\xi)=\widehat a(\xi),\qquad Q(\xi)=|F(\xi)|^2.
\]
Then
\[
 \widehat g=FQ,\qquad
 B(\xi):=\widehat j(\xi)=F(2\xi)\overline{F(\xi)}.
\]
Here 2xi means the doubled character; it does not assume that doubling permutes the dual group.

The pointwise identities in Section3 become
\[
 F\star F=F,\qquad F\star B=F,\qquad B\star B=B,
\]
\[
 F\star(FQ)=(2m-1)F,
\]
\[
 (FQ)\star B=B+(2m-2)F,
\]
and
\[
 \boxed{(FQ)\star(FQ)=2FQ-B+4(m-1)^2F.}
\]
The factor B couples the phases of F at xi and 2xi. Replacing these identities by bounds involving Q alone discards that phase information.

For integer sets, the analogous identities hold on the circle: use the trigonometric polynomial F(theta)=sum_{a in A}exp(-2pi i a theta), and replace normalized finite sums over characters by Haar integration on the circle.

## 5. What the zero-frequency reductions contain

At the trivial character, F(0)=m, Q(0)=m^2, and B(0)=m^2. The boxed identity reduces to
\[
 \frac1M\sum_\xi |F(\xi)|^6
 =2m^3-m^2+4m(m-1)^2
 =6m^3-9m^2+4m,
\]
the already known exact sixth energy.

The Boolean identity for j gives
\[
 \frac1M\sum_\xi Q(\xi)Q(2\xi)=m^2.
\]
The products aj=a and gj=j+(2m-2)a also give the mixed phase moments
\[
 \frac1M\sum_\xi F(\xi)^2\overline{F(2\xi)}=m,
\]
\[
 \frac1M\sum_\xi F(\xi)^2Q(\xi)\overline{F(2\xi)}
 =3m^2-2m.
\]
These right-hand sides count the corresponding trivial B3 configurations. Their full frequency-dependent convolution identities contain more information than these scalar moments.

## 6. Formal core and remaining question

The proposed W34DoubleSigned module proves the finite natural/integer statements used by the current worker:

- injectivity of (u,v) mapsto 2u-v on A product A;
- exact image cardinality m^2;
- inclusion of the integer cast of A in that image;
- exclusion from A when u!=v;
- exact singleton ordered signed-triple fiber at an outside doubled value.

The module imports the existing checked signed-fiber API. The written Fourier identities have not been converted into a density bound. The remaining task is to obtain a useful inequality from their simultaneous phase coupling, together with the exact B3 fibers, without replacing them by a relaxation already known to admit densities above one.
