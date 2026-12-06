# The signed inverse of a Vega graph and its complete degree-one-third polytope

Let \(J=\Upsilon_i^{\mu\nu}\), \(i\ge2\), let \(A\) be its adjacency matrix, let \(k=9i-6-\mu-\nu\), and let \(\omega\) be the positive integer weighting with \(A\omega=k\mathbf1\) and \(\sum\omega=3k-1\) from §4.1 of Łuczak, Polcyn and Reiher. There is an explicit symmetric integer matrix \(D\) with
\[
 AD=I+\mathbf1\omega^\mathsf{T},\qquad A^{-1}=D-\omega\omega^\mathsf{T}/k .
\]
Its negative entries consist of at most two disjoint symmetric pairs, each of value \(-1\). This yields the following complete vertex counts for the polytope of real probability weights \(w\ge0\) satisfying \(Aw\ge\mathbf1/3\).

| Host | Number of vertices |
|---|---:|
| \(\Upsilon_i^{00}\) | \(3i+21\) |
| \(\Upsilon_i^{01}\), \(\Upsilon_i^{10}\) | \(3i+11\) each |
| \(\Upsilon_i^{11}\) | \(3i+5\) |

The construction below lists every vertex explicitly. In particular the doubly deleted host has a simplex of degree-one-third weightings. This describes the threshold polytope for every index, including arbitrarily large ones. It also gives the signed enclosing simplex at every larger minimum degree.

## The integer matrix

Index the core by \(\mathbb Z/(3i-1)\) with adjacency differences \(i,\ldots,2i-1\), and put \(d=2i-1\). Label the six ring positions \(0,\ldots,5\) in cyclic order \(a,v,c,u,b,w\), using ring indices only in statements about the ring. Ring position \(r\) sees core class \(r\bmod3\). The three classes are the initial \(i\), middle \(i\), and final \(i-1\) coordinates of the core. The remaining vertices \(x,y\) see respectively the even and odd positions on the ring, and see one another.

For the full host, use these symmetric blocks to define \(D\).

- On the core, put ones on the diagonal and at cyclic difference \(\pm i\). Replace the entries \((0,d),(d,0)\) by \(-1\).
- An ordinary core vertex has entry one against all six ring vertices. Vertex \(0\) has entry one only against ring class zero, and \(d\) only against ring class one. All core entries against \(x,y\) vanish.
- Every entry of the ring square starts at \(i-1\). Add one on the diagonals of the four vertices of classes zero and one. Subtract one at the opposite pair of class-two vertices, in both orientations.
- Between the ring and the two tips use the graph's adjacency entries. On the tips use the square with diagonal one and off-diagonal minus one.

The full regular masses are three at ordinary core vertices, one at \(0,d,x,y\), \(3i-2\) at the four ring vertices of classes zero and one, and \(3i-3\) at both ring vertices of class two.

## Verifying the inverse at every index

Write \(C\) for the core adjacency matrix and \(S\) for its unit cyclic shift. The three cyclic intervals of shifts in \(C(I+S^i+S^{-i})\) cover the circle exactly once, with a second copy of zero. Hence this product is the all-ones matrix plus \(I\).

For an ordinary core column of \(D\), the three marked positions \(v,v+i,v-i\) occupy all three core classes. Every core row therefore gives \(3+\mathbf 1_{u=v}\) after its two ring neighbours are included. Every ring row reads one marked core entry and two ring entries; each tip reads three ring entries. These are exactly the entries of \(I+\mathbf1\omega^\mathsf{T}\).

In column zero the signed core vector is \(e_0+e_i-e_d\). The correction to the cyclic identity is \(-2Ce_d\), cancelled by the two marked ring vertices of class zero because the core neighbourhood of \(d\) is precisely that class. The signed core totals per class are \((1,0,0)\). Each ring vertex outside class zero sees one of the two marked ring vertices, and each tip sees one. This proves the identity in column zero. In column \(d\), interchange the two exceptional vertices and the first two classes. The core neighbourhood of zero is precisely class one. For column \(x\), the even ring entries are one and the tips have signs \(+1,-1\). An even ring row obtains one from \(x\), an odd row obtains two from ring neighbours and minus one from \(y\), and each core vertex sees one even position. The tip rows give two at \(x\) and one at \(y\). Interchanging the parities proves the other tip column.

For a ring column \(r\), with core class \(j\), its core vector is \(\mathbf1-[j\ne0]e_0-[j\ne1]e_d\), where brackets denote indicator values. Its ring vector is \((i-1)\mathbf1+u_r\), with \(u_r=e_r\) for \(j<2\) and \(u_r=-e_{r+3\bmod6}\) for \(j=2\). Its tip coordinate of parity \(r\) equals one. A core row in class \(\ell\) gives
\[
 3i-2-[j\ne0][\ell=1]-[j\ne1][\ell=0]
       +[j=\ell]\bigl(1-2[j=2]\bigr).
\]
This equals \(\omega_r\) in every case. A tip also gives \(\omega_r\), as its sum on \(u_r\) and its edge to the opposite tip contribute one when \(j<2\) and zero when \(j=2\). A ring row \(s\) gives \(3(i-1)\), plus
\[
 [s\bmod3=j<2]+(\text{six-cycle adjacency}\,u_r)_s+
 [s\bmod2=r\bmod2].
\]
For \(j<2\) this correction is \(1+[s=r]\). For \(j=2\), the ring neighbours of \(r+3\) are the two vertices of parity \(r\) other than \(r\), so the correction is \([s=r]\). This finishes the product identity.

The right side \(I+\mathbf1\omega^\mathsf{T}\) is invertible, since \(1+\sum\omega=3k\). Consequently \(A\) is invertible. Subtracting \(A\omega\omega^\mathsf{T}/k=\mathbf1\omega^\mathsf{T}\) gives the stated inverse formula.

## The two deletions

To remove \(z=y\) or \(z=d\), let \(f=D_{\cdot z}\), replace \(D\) by \(D-ff^\mathsf{T}\), replace \(\omega\) by \(\omega-f\), and restrict to the surviving vertices. Here \(D_{zz}=\omega_z=1\), so the discarded row and column of the corrected matrix vanish. On surviving rows the original identity gives \(Af=\mathbf1\). Hence the new adjacency matrix and new data satisfy the same identities with \(k\) decreased by one. The two updates commute because \(D_{yd}=0\).

For \(y\) the signed correction \(f\) is one at \(y\) and the three odd ring positions, minus one at \(x\), and zero elsewhere. For \(d\) it is one at \(d,i-1\) and both ring vertices of class one, minus one at core vertex zero, and zero elsewhere. These are exactly the two signed regular-mass corrections in the literature. Directly in the displayed blocks the only negative entries on surviving indices are the two orientations of \((0,d)\) if both survive and of \((x,y)\) if both survive. For example, within the ring a single correction subtracts one only from the square on its positive ring positions. The odd class-one vertex can have its diagonal reduced twice, from \(i\). The original \(i-2\) entries of the opposite class-two pair are never reduced. Thus the description applies also at \(i=2\). Both entries on the diagonal of each surviving exceptional pair remain one, and all entries between distinct surviving pairs vanish.

## Higher degree and the endpoint

For \(t=K/(3K-1)\), with real \(K\ge k\), the polytope specified by \(\sum w=1,\ Aw\ge t\mathbf1\), before imposing \(w\ge0\), is the convex hull of
\[
    \frac{\omega+(K-k)D_{\cdot j}/\omega_j}{3K-1}.
\]
This follows by putting \(s=Aw-t\mathbf1\) and using \(\omega^\mathsf{T}s=k-(3k-1)t\). The case \(K=k\) reduces to the regular weighting. At \(t=1/3\) the corresponding signed vertices are \(D_{\cdot j}/(3\omega_j)\). Indeed \(\mathbf1^\mathsf{T}D=3\omega^\mathsf{T}\), which also follows by multiplying \(AD=I+\mathbf1\omega^\mathsf{T}\) by \(\omega^\mathsf{T}\). It follows that the physical endpoint polytope is the section of the cone \(b\ge0,\ Db\ge0\) given by
\[
               w=\frac{Db}{3\omega^\mathsf{T}b},\qquad b\ne0 .
\]
Conversely \(Aw-\mathbf1/3=b/(3\omega^\mathsf{T}b)\), so the normalized \(b\) is unique.

## All extreme rays

Call the members of the surviving exceptional pairs special. For each pair \((p,q)\), include the ray \(e_p+e_q\). For every nonspecial \(j\), start a vector with \(b_j=1\). At each surviving pair, independently choose one of the following contributions:
\[
 0,\qquad D_{qj}e_p\ \text{if }D_{qj}>0,\qquad
 D_{pj}e_q\ \text{if }D_{pj}>0.
\]
All other coordinates are zero. Applying \(b\mapsto Db/(3\omega^\mathsf{T}b)\) lists the vertices.

To prove completeness, first subtract the common part of \(b_p,b_q\) in each pair as a nonnegative multiple of \(e_p+e_q\). Feasibility for the remaining difference \(b_p-b_q\) then means it belongs to the interval
\[
 -\sum_{j}D_{pj}b_j\ \le b_p-b_q\le\ \sum_j D_{qj}b_j
\]
with \(j\) nonspecial. Fix the sign of the difference. It can be written as a sum of contributions of that sign from each \(j\), bounded separately by the corresponding endpoint coefficients times \(b_j\). The choices for different pairs are independent. For a fixed \(j\) the resulting box is the convex hull of its corners, which are among the listed vectors. This proves generation. Each balanced-pair ray is extreme by its support. For a ray with one nonspecial coordinate, any nonnegative decomposition must use that same nonspecial support, and every zero or saturated pair coordinate forces the identical endpoint in each summand. This proves extremality. Invertibility of \(D\) gives a distinct physical vertex for each ray.

For the full host, there are \(3i+3\) nonspecial donors. The core donors at \(i-1,i\) each admit one extra choice. Of the six ring donors, four admit four choices and two admit two, giving fourteen extra choices beyond their six zero choices. The two balanced-pair rays give \(3i+21\) in total. For deletion of \(d\), the remaining tip pair has six ring donors with one extra choice each. For deletion of \(y\), the remaining core pair has the two exceptional-adjacent ordinary core donors and the four matching ring donors, again six extra choices. With \(3i+4\) nonspecial donors and one balanced-pair ray this gives \(3i+11\) in either case. Double deletion leaves \(3i+5\) donors and no clipping pairs.

The file `vega_signed_inverse.py` constructs the signed inverse, checks the product by multiplication on original adjacency matrices, and compares the explicit vertex list with an independent rational elimination and face enumeration. The proof above establishes the identities for all \(i\).

Source for the host and the regular masses: Łuczak, Polcyn and Reiher, *Andrásfai and Vega graphs in Ramsey–Turán theory*, §4.1 and Fact 4.2. [Author manuscript](https://epub.sub.uni-hamburg.de/epub/volltexte/2020/111861/pdf/840.pdf).
