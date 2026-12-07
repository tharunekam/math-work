# A cap in a quotient cannot contain the projected short set

In the regular ternary 2,187-point candidate, the projective space of axes is \(\mathrm{PG}(6,3)\). There are 109 selected planes, each with four short axes. All 112 shorts form a cap and their nonnegative weights total 108. Every projective axis \(x\) has selected-plane degree \(1+3w(x)\); assign weight zero to nonshort axes.

Fix an axis \(z\), put \(t=w(z)\), and let \(C\) be **any** cap of \(m\) points in the projective quotient by \(z\). Let \(T\) be the union, with \(z\) removed, of its \(m\) projective rays. Let \(U\) be the total weight of axes outside \(T\cup\{z\}\). Then
\[
 W(T)+m\le146+2t,\qquad U+3t\ge m-38.
\]
To prove this, each ray gives three nonvertex points, so the total incidences of \(T\) with selected planes is \(3m+3W(T)\). A plane missing \(z\) projects injectively to a ternary projective plane and contains at most four points of \(T\). A plane through \(z\) projects to a line meeting the cap in at most two points, hence contains at most six points of \(T\). Exactly \(1+3t\) selected planes pass through \(z\). Consequently \(3m+3W(T)\le4\cdot109+2(1+3t)\). Substitute \(W(T)+t+U=108\).

**Every projection of the short set has a collinear triple of distinct images.** For an ordinary vertex, a cap image of all shorts would have \(m\ge56\) by the two-shorts-per-ray bound, but \(t=U=0\) forces \(m\le38\). For a short vertex, its 111 other shorts lie on distinct rays and would give \(m=111\), whereas \(m\le38+3t\le74\). The weight bound \(t\le12\) follows because the \(1+3t\) selected planes through a short each contain three additional shorts, and these triples are disjoint. Two planes sharing two shorts would share an ordinary point of degree one on their common line.

In particular, a lift of a 56-cap with two shorts on each ray can never realize this model, for any choice of the two lifts in each fibre. More quantitatively, a cone over a 56-cap centered at an ordinary point misses at least 18 units of positive short weight. Hill's 56-cap is the largest cap in \(\mathrm{PG}(5,3)\) and is projectively unique. Both inequalities above are independent of that classification. [Edel, Ferret, Landjev and Storme on the Hill cap](https://www.yvesedel.de/Papers/EFLS.pdf)

## Arbitrary center

Let \(E\) have vector rank \(e\ge1\), let \(C\) be an \(m\)-cap in \(V/E\), and put \(r=3^{e-1}\). The cone contains \(3rm\) noncenter axes. Let \(a,b,c,d\) be the numbers of selected planes meeting \(E\) in vector dimensions \(3,2,1,0\). Write \(w\) for weight in the cone outside the center, \(t=W(E)\) and \(u=108-t-w\). Plane intersections with the noncentral cone have capacities \(0,9,6,4\) respectively: the image point, line and plane hold at most one, two and four points of a cap, and every image axis in a host meeting \(E\) in dimension \(j\) has \(3^j\) preimages in that host outside \(E\). Hence
\[
 3rm+3w\le9b+6c+4d,\quad
 a+b+c+d=109,\quad 13a+4b+c=(3r-1)/2+3t .
\]
Eliminating \(c,d,w\) gives the general form
\[
 \boxed{u+3t\ \ge\ r(m-1)-37+10a+b.}
\]
For a center line and a 20-cap in the quotient this gives \(u+3t\ge20+b\). For a center plane and a 10-cap in the quotient it gives \(u+3t\ge44+10a+b\). If that plane is a selected host, then \(a=1\) and \(b=0\), so the lower bound becomes 54.

## Independent count specific to Hill's cap

In the quotient \(\mathrm{PG}(5,3)\), all hyperplanes cut the Hill cap in 11 or 20 points. Of the 364 hyperplanes, 56 cut it in 11 points. Each cap point lies on 11 of those 56 small hyperplanes and each noncap point lies on 20. Indeed, there are 121 hyperplanes on a point and 40 on a pair; the total incidences through a cap point are \(121+55\cdot40\) and through a noncap point are \(56\cdot40\). [Hill cap intersection sizes](https://www.yvesedel.de/Papers/EFLS.pdf)

Pull back these 56 small hyperplanes to the ambient space. Each has weight \(24+3a_H\), where \(a_H\) counts its contained hosts. The weighted double count gives
\[
 56\cdot24+3\sum_H a_H=56t+11(108-t-U)+20U,
 \qquad \sum_H a_H=15t+3U-52 .
\]
The sum is congruent to two modulo three. For a doubled-Hill configuration with ordinary center this would say \(1344\le1188\), independently excluding it.

The stock Lean module proves the finite sum capacity, the arithmetic implications for point and general centers, and the Hill small-hyperplane flag counts. The finite incidence and field-geometric input to these arguments is stated above. [Lean source](ConeMultiplicity.lean)
