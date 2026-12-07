# Rare planar distances from line marks with small doubling

Let \(A\) be a set of \(n\) points in the Euclidean plane. Let \(R\) count the positive distances realized by at most \(n\) unordered pairs. Suppose \(j\ge2\) points of \(A\), after a similarity, have the form \((b,0)\) for \(b\) in a set \(B\) of \(j\) distinct real numbers. Write
\[
 Q(W)=\{\textstyle\sum_{\nu=1}^r z_\nu t_\nu:\ z_\nu\in\mathbb Z,\ |z_\nu|\le W\}.
\]
Assume \(B\subset a_0+Q(M)\), where the \(t_\nu\) are arbitrary fixed real numbers and \(M\ge1\). For some constant \(C_r\) depending only on \(r\), put
\[
 J=32(n+1)(M+1),\qquad
 H=\max\{2,\exp(C_r\log J/\log\log J)\}.
\]
Then
\[
                         R\ \ge\ j-1-4\sqrt{nH}.                    \tag{1}
\]
No restriction is imposed on the other sites or on arithmetic relations among the steps. Translating the horizontal origin, take \(a_0=0\).

For \(M\le n^K\) with \(K,r\) fixed, the error in (1) is \(n^{1/2+o(1)}\), uniformly over the steps. If \(|B-B|\le K j\) for fixed \(K\), the same error bound holds with no given progression. Indeed Plünnecke's inequality gives a nonempty \(X\subset B\) with \(|X-B-B|\le K^2|X|\), so that \(|B+B|\le K^2j\). The Green–Ruzsa theorem places \(B\) in a coset progression of bounded rank and size \(O_K(j)\). The finite subgroup of \((\mathbb R,+)\) is trivial. A proper containing progression of this bounded volume has longest side \(O_K(j)\). One can equally take the torsion-free Freiman theorem. Thus \(R\ge(1-o(1))j\) whenever \(j\ge n^{1/2+\varepsilon}\) with fixed \(\varepsilon>0\) and \(K\) fixed. A progression of equally spaced sites alone gives exactly \(j-1\) rare distances. [Green and Ruzsa, Theorem 1.1](https://arxiv.org/abs/math/0505198)

In particular a fixed positive density of arbitrary collinear points has the sharper error \(R\ge j-O_\delta(\sqrt n\exp(O_\delta(\log n/\log\log n)))\) for \(j\ge\delta n\). If \(R<j-1\), the count \(D\) of all positive lengths satisfies \(D+1\le n/2+R\), by charging every frequent length at least \(n+1\) of the \(\binom n2\) pairs. Since \(|B-B|\le 2D+1\), this gives bounded doubling with a constant depending only on \(\delta\). If \(R\ge j-1\) the estimate is immediate.

A stronger version retains the full old spectrum. Put \(\ell=(|B-B|-1)/2\). If \(\ell\le Cn\) and \(|B-B|\le K j\), for fixed \(C,K\) one obtains \(R\ge\ell-O_{C,K}(n^{1/2+o(1)})\). Indeed it suffices to consider \(R<\ell\), so \(Z\le(C+1/2)n\). For \(j\ge c_C\sqrt{Hn}\), (2) and (3) below give \(g=O_C(n/j)\) and \(P=O_C(\sqrt{Hn})\). For smaller \(j\), use \(\ell\le Kj/2\). Thus any fixed positive-density line supplies \(R\ge(1-o_\delta(1))\ell\), uniformly over the line set. For \(\ell\le Cn\) use \(|B-B|\le(2C+1)n\) and \(j\ge\delta n\). For \(\ell>Cn\), the global pair budget permits fewer than \(n/2\) frequent distances, giving \(R\ge(1-1/(2C))\ell\). Let \(C\) grow after fixing the desired relative error.

When \(R<j-1\) and \(j>4\sqrt{Hn}\), the number \(P\) of frequent old lengths actually satisfies
\[
             P\le\min\{4\sqrt{Hn},\,128H(n/j)^2\}.
\]
Every positive horizontal distance has fewer than \(n\) horizontal edges in the entire configuration, by orienting edges rightward. Every frequent old length must therefore occur at two distinct heights. Each pair of parts at different heights supplies at most \(H\) such length values, by the factorization below. It follows that \(P\le H\binom{s}{2}<128H(n/j)^2\). For fixed-density marks and \(D=O(n)\), this counts all frequent old lengths by \(n^{o(1)}\). The earlier W50 paper already proves the sharper noncollinear fixed-density two-palette conclusion \(R\ge\lfloor 3j/2\rfloor-n^{o(1)}\), including the sharp order of its error. The component proof here reaches structured sublinear marks and tracks the entire old difference set. [Earlier W50 dense-line result](../../notes/sharp-rare-distances-from-a-dense-line.md)

## Factorization input

For two translates of rank-at-most-\(r\) real progressions of coefficient width \(J\), and any fixed nonzero real number \(w\), the number of ordered pairs of factor values \(xy=w\) is at most \(H\), enlarging \(C_r\) if necessary. Mei-Chu Chang proves this for complex generators, unrelated translations and possibly nonproper progressions. The estimate counts distinct factor values, which is exactly what the two injections below require. [Chang, Proposition 3, Remark 1 and equation (3.3)](https://math.ucr.edu/~mcc/paper/110%20Factor.pdf)

## Observer components

Make a graph on all sites \((x,h)\in A\). Join two sites \((x,h),(y,k)\) when \(|h|=|k|\) and either \(x-y\in B-B\) or \(x+y\in B+B\). Take one actual representative per connected component, and let \(g\) be their number.

A representative \((x,h)\) assigns \((b-x)^2+h^2\) to each \(b\in B\). Every value has at most two inverse images. Two representatives at the same absolute height have disjoint value sets, since equality would give \(x-y=b-c\) or \(x+y=b+c\). At distinct absolute heights a coincidence obeys
\[
          (b-c-x+y)(b+c-x-y)=k^2-h^2\ne0.
\]
The two ordered factors determine \(b,c\), and lie in translates of \(Q(2M)\). There are at most \(H\) such ordered pairs. With \(Z=D+1\) allowing the zero distance to a marked observer, Cauchy–Schwarz on the combined multiplicities of the \(jg\) observations gives
\[
                      j^2g\le Z(2j+H(g-1)).                       \tag{2}
\]

## Bounded progression descriptions for the sites

For a component fix representative \((x_0,h_0)\), a spanning tree and a signed description for each tree edge. A site \(v\) in this component has horizontal coordinate
\[
                        x_v=\sigma_v x_0+e_v,\qquad
             \sigma_v\in\{-1,1\},\qquad e_v\in Q(2nM).
\]
Indeed each tree edge changes the present horizontal coordinate by \(x\mapsto\pm x+e\) with \(e\in Q(2M)\), and the tree path has at most \(n-1\) edges. First split the component by \(\sigma_v\) and its actual signed height. This produces at most four parts.

Call a positive distance old if it is \(|b-c|\) for distinct \(b,c\in B\). Across distinct components no old horizontal edge is possible because its endpoints would be adjacent in the graph. If an old horizontal edge in the component joins opposite signs, then \(2x_0\in Q((4n+2)M)\), by subtracting the two signed descriptions and using \(B-B\subset Q(2M)\). In that case rewrite all negative-sign coordinates as \(x_0+(e_v-2x_0)\), and partition only by actual height. If there is no such edge, keep the original split. We obtain \(s\le4g\) horizontal parts with all old horizontal edges internal. Each part lies in a horizontal translate of \(Q((6n+2)M)\). The path construction bounds the coefficients even when the full additive subgroup generated by the steps has arbitrarily large elements.

## Pair counts and the conclusion

For parts at different heights, let \(v\ne0\) be the height difference, \(z\) the signed difference between a site on the second part and a site on the first, and \(d>0\) an old length. A hit satisfies
\[
                            (d-z)(d+z)=v^2\ne0.
\]
Here \(d\in Q(2M)\), and \(z\) belongs to a single translate of \(Q((12n+4)M)\) fixed by the two parts. Both factors therefore belong to specified translates with widths at most \(J\). The ordered factors determine \(d,z\). There are at most \(H\) admissible signed offsets, and each supports at most \(\min(h_i,h_k)\) pairs when the two populations are \(h_i,h_k\).

Let \(P\) be the number of frequent old lengths. Within one part of \(h\) points, orient its pairs by increasing horizontal coordinate. The \(i\)-th point, numbered from one, has at most \(\min(P,h-i)\) outgoing edges of a frequent old length. Summing over \(i\) leaves a deficit of at least \(\tfrac P2\min(h,P)\) against \(Ph\). Every one of the \(P\) lengths needs more than \(n\) pairs. Summing the deficits and charging different-height pairs gives
\[
       P\sum_i\min(h_i,P)\le2H\sum_{i<k}\min(h_i,h_k).
\]
For \(P>0\) use \(\sum_{k\ne i}\min(h_i,h_k)\le\min(sh_i,n)\le\max(s,n/P)\min(h_i,P)\) to conclude
\[
                           P\le\max(Hs,\sqrt{Hn}).                \tag{3}
\]

Assume \(R<j-1\) and \(j>4\sqrt{Hn}\), since in the other cases (1) is immediate. Then \(Z\le3n/2\), and (2) gives \(g\le 2Zj/(j^2-ZH)<4n/j\). Consequently \(Hs\le 4Hg<16Hn/j<4\sqrt{Hn}\). By (3) at most \(4\sqrt{Hn}\) old lengths are frequent. Looking from the leftmost mark gives \(j-1\) distinct old lengths and proves (1).

This is an ordinary proof using the published factorization and additive structure theorems. The local computational checks accompanying it test the component construction, the exact factor injections and representative energy on finite examples. The earlier horizontal forward-deficit and conditional arithmetic Lean files apply to the combinatorial part.
