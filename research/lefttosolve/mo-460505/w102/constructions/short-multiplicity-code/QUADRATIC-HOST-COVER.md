# A quadratic graph covers PG(6,3) with 117 planes

Take \(F=\mathbb F_{27}\), and write the seven-dimensional ternary vector space as \(\mathbb F_3\oplus F\oplus F\). For \(x\in F\) set \(v(x)=(1,x,x^2)\). For each of the 117 affine ternary lines \(L=x+\langle d\rangle_{\mathbb F_3}\) of \(F\), take the projective plane spanned by the three graph points above \(L\). A vector basis is
\[
 (1,x,x^2),\qquad (0,d,2xd),\qquad (0,0,d^2).
\]
It follows by expanding \((x+td)^2\) at \(t=0,1,-1\). Parallel affine lines of direction \(d\) have the common projective point \(P_d=[0:0:d^2]\). As \(d\) ranges over 13 projective directions these points form the full projective plane at vertical infinity: squaring is a permutation on the multiplicative quotient \(F^\times/\{\pm1\}\), which has odd order 13.

Planes above nonparallel affine lines have disjoint infinite lines because their horizontal directions and their vertical projective squares are distinct. If the underlying affine lines meet at \(y\), their vertical fibres over \(y\) are \(v(y)+\langle(0,0,d^2)\rangle\) and \(v(y)+\langle(0,0,e^2)\rangle\), meeting precisely at \(v(y)\). Planes over distinct parallel lines have disjoint finite parts and meet precisely at \(P_d\): equality of another infinite direction would imply \(2(x-y)d\in\langle d^2\rangle\), that is, the same affine line.

Thus each \(v(x)\) has multiplicity 13 and each \(P_d\) multiplicity nine. Every other point in any selected plane is private. Each plane has the three \(v\)-points and one \(P_d\) as a quadrangle, and its nine other projective points are private. These points cover **all** of \(\operatorname{PG}(6,3)\): \(117\cdot9+27+13=1093\). This construction satisfies full ambient point coverage and the single-intersection property. Its 13 vertical infinity points are coplanar and include 52 collinear triples, ruling out the required global short cap.

In fact a completion can retain at most **45** of these 117 particular host planes. At most four of the thirteen \(P_d\) may belong to its short cap. For each of the other nine directions, at most one of the nine parallel-class planes can be retained: two would share \(P_d\) and force it short. The capacity is \(4\cdot9+9=45\). This excludes a repair that retains most of the quadratic-graph host collection. [Finite coordinate checker](verify-quadratic-host-cover.py)

## A projection test for the minimum-support witness

More generally, let a completed vector-host cover have any linear quotient from its seven-space onto a four-space, with projective centre the plane \(K\). Each host whose projection has vector rank at most two meets \(K\). The number of such hosts is at most the total host-point incidences on \(K\), namely
\[
 13+3\sum_{s\in S\cap K}w_s.
\]
A projective plane contains at most four of the short cap points. For the [explicit 30-support example](MINIMUM-SUPPORT.md), all weights are at most four, so at most 61 hosts can project to lines or points. A realization in which the 27 original positive vertices project to the original affine grid would send the host of each of its 108 retained triples to an affine line: each host is spanned by three noncollinear original short points. This exceeds 61. The calculation excludes such quotient-preserving projective realizations of the abstract incidence example, without assuming a quadratic graph formula. The [earlier geometric support theorem](../support31/SUPPORT-31.md) separately excludes full ternary completions with this support size even without the projection hypothesis. The projection test gives an immediate obstruction to this particular realization route.
