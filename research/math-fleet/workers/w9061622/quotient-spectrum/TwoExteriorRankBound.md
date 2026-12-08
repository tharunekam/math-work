# A degree bound for two-exterior families of odd leave squares

**Theorem.** Let \(G\) be a finite simple graph with no four-cycle. Its leave joins distinct pairs having no common neighbor in \(G\). Let \(S\) be the union of a nonempty collection of \(p\) entire four-cycle components of the leave, each of whose four vertices has odd degree in \(G\). Suppose each vertex of \(S\) has exactly two neighbors outside \(S\). Their common degree satisfies \(D\le21\). This concerns a specified family inside one host and imposes no degree assumption on the exterior.

## Graph identities

The small odd-component theorem of W9061569 gives common degree \(D\), one alternating host matching inside each square, and either a zero matrix or a permutation commuting with the aligned leave-cycle matrices on each cross block. Let \(Q\) record the nonzero cross blocks. It has \(p\) vertices, adjacency \(A\), and even degree \(q=D-3\). Put \(s=|V(G)\setminus S|\). The case \(q=0\) already satisfies the claim.

The two host neighbors outside of each core vertex are the hub of its opposite pair and its singleton. The two hubs of a component are distinct, its four singletons are distinct, and the six labels differ. For the row \(d_i\) of exterior multiplicities this gives \(\sum d_i=8\), \(\sum d_i^2=12\). Each pair of vertices from distinct components has one common neighbor. Counting their 16 two-walks, in the endpoint components, in other components, and outside, yields
\[
16=8 A_{ij}+4(A^2)_{ij}+d_i\mathbin{\cdot}d_j\quad(i\ne j).
\]
Consequently adjacent quotient pairs have codegree at most two and nonadjacent pairs at most four. Summing these upper bounds from one component gives \(4p\ge q(q+1)+4\). The two-exterior overlap argument also gives \(2p\le q(q+1)+2\). For completeness, nonadjacent pairs have codegree at least one, and equality forces identical exterior rows by the norm bound. At most two components realize a given row, as each of its four singleton labels can have only one common neighbor with each of the two specified hubs. There is therefore at most one exceptional nonneighbor per component. The lower bound on the number of nonreturning two-walks is \(2(p-1-q)-1\), and parity gives the asserted upper bound.

Write \(X\) for the exterior set. Relative to the closed quotient neighborhood of any component, at most three vertices of \(X\) are outside the union of the six-element boundaries. Such a vertex must meet each opposite pair through its hub or through both singleton witnesses. Each of the four signatures uses at least two witnesses, so no signature repeats. The signature using all four singletons is incompatible with either mixed signature, again by uniqueness of common neighbors. This gives \(s\le6q+9\).

For \(w\in X\), write \(k_w=|N(w)\cap S|\) and \(t_w=|N(w)\cap X|\). Every vertex of \(S\) has exactly one common neighbor with \(w\), and every vertex of \(S\) has \(q+1\) neighbors in \(S\). Hence
\[
 4p=(q+1)k_w+\sum_{u\in N(w)\cap X} k_u,\qquad \sum_{w\in X}k_w=8p.
\]
It follows that \(k_w\le4p/(q+1)\) and \((q+1)(s-2q-2)\le\sum t_w\). Since \(G[X]\) is four-cycle-free, \(\sum t_w(t_w-1)\le s(s-1)\) by counting common neighbors. Cauchy gives
\[
 2q+2\le s,\qquad (q+1)(s-2q-2)\le \tfrac{s}{2}(1+\sqrt{4s-3}).
\]

## The three exterior row spaces

Write the host adjacency with upper-left block \(C\) on \(S\) and upper-right block \(B\) from \(S\) to \(X\). Let \(L\) be the disjoint union of the \(p\) leave squares on \(S\). The host-square codegree identity on this block is
\[
 BB^\mathsf{T}=J+(q+2)I-L-C^2.
\]
The internal matching, all cross permutations and all zero cross blocks intertwine the square matrices, so \(C\) commutes with \(L\). Also \(J\) commutes with \(L\) because every row and column of \(L\) sums to 2. Therefore \(BB^\mathsf T\) preserves the pairwise orthogonal \(2,-2,0\) eigenspaces of \(L\), of dimensions \(p,p,2p\). Their images under \(B^\mathsf T\) are mutually orthogonal in \(\mathbb R^s\). On each square use, respectively, the normalized constant vector, the normalized alternating vector, and an orthonormal basis of the remaining two-dimensional space.

* On the constant space \(C=I+A\). The Gram matrix is \(4J+qI-(I+A)^2\). Write \(H=q^2+q+1\). Its principal eigenvalue is \(4p-H>0\), since the diagonal entries are 3 and all Gram entries on this space are nonnegative. In fact \(4p-H\ge16p/s\), by Cauchy applied to the column sums of the multiplicity matrix \((d_i)\), whose entries sum to \(8p\). If \(s\le T\) and \(T>4\), this implies \(p\ge TH/[4(T-4)]\). Let \(r_0\) be the remaining Gram rank. Its trace is \(H-p\), so \(r_0q\ge H-p\). For nonsquare \(q\) the two eigenvalues \(\pm\sqrt q\) of \(I+A\) have equal multiplicities, including if both are absent. Indeed the characteristic polynomial has rational coefficients (the principal eigenvalue \(q+1\) is rational). Their multiplicities exhaust all but \(r_0\) of the nonprincipal eigenvalues. The others have sum \(p-q-1\), squared sum \(r_0q-H+p\). Thus
\[
 (p-q-1)^2\le r_0(r_0q-H+p),\qquad p-1-r_0\equiv0\pmod2.
\]
* On the alternating space \(C=M=-I+T_\pm\), where \(T_\pm\) is a signed adjacency matrix on the edges of \(Q\). The internal matching interchanges the even and odd labels. Each cross permutation preserves or interchanges those two classes and thus contributes \(+1\) or \(-1\). The Gram is \((q+4)I-M^2\) with rank \(r_1\). Since \(\operatorname{tr}M=-p\), \(\operatorname{tr}M^2=p(q+1)\), its trace is \(3p\) and \(r_1(q+4)\ge3p\). If \(q+4\) is nonsquare, rational conjugacy now gives
\[
 p^2\le r_1(r_1(q+4)-3p),\qquad p-r_1\equiv0\pmod2.
\]
* On the remaining two coordinates of each square, the Gram is \((q+2)I-M_2^2\). Here \(M_2\) denotes \(C\) restricted to the zero space. Each diagonal block is orthogonal with trace zero, and each cross block from a quotient edge is an orthogonal \(2\times2\) transformation. Their squared Frobenius norms give \(\operatorname{tr} M_2^2=2p(q+1)\), hence Gram trace \(2p\) and \(r_2(q+2)\ge2p\). When \(q+2\) is nonsquare, \(2p-r_2\) is even by conjugacy. The zero space is rational, for instance its square vectors are spanned by \((1,1,-1,-1)\) and \((1,-1,-1,1)\) in cyclic order. Scaling these equally preserves rational entries for \(M_2\).

Orthogonality of the images proves the joint constraint \(1+r_0+r_1+r_2\le s\).

## All large degrees

For \(q\ge72\) even, the exterior bounds imply \(s\le5q/2\). Indeed put
\[
 f(x)=q+1-2(q+1)^2/x-(1+\sqrt{4x-3})/2.
\]
The degree bound gives \(f(s)\le0\). From \(z=5q/2+1\) to \(6q+9\) its derivative is at least \(2/49-1/25>0\), since \(x\le7(q+1)\) and \(\sqrt{4x-3}>25\). Put \(y=2(q+1)(z-2q-2)-z>0\). Expanding gives \(2[y^2-z^2(4z-3)]=2q^4-139q^3-100q^2+12q+16>0\), since \(2q-139\ge5\). Therefore \(f(z)>0\) and \(s<z\).

Set \(T=5q/2,\ R=T-1,\ P=TH/[4(T-4)]\). If \(q\) is nonsquare, using \(r_0\le R\) in its trace estimate gives
\[
 F(p)=(p-q-1)^2-R(Rq-H+p)\le0.
\]
Both factors in the Cauchy right-hand side are nonnegative and grow on replacement of \(r_0\) by \(R\). But \(F\) increases for \(p\ge P\) since \(P\ge H/4\) and \(2(p-q-1)-R>0\). Direct algebra gives
\[
 F(P)=\frac{5q(5q^5-380q^4+1609q^3-2412q^2+1057q+544)}{16(5q-8)^2}>0.
\]
The numerator is positive for \(q\ge76\) by grouping the first pair and the second pair, and direct substitution verifies \(72,74\).

It follows that \(q\ge72\) would be an even square, hence \(q\ge100\). Now \(q+4\) lies strictly between \(q\) and its next square. The alternating-space trace bound and \(r_1\le T\) imply \(p^2+3Tp-T^2(q+4)\le0\). The left side increases in \(p\). Substituting \(H/4\le p\) and multiplying by 16 gives
\[
 q^4-68q^3-367q^2+32q+1>0.
\]
For \(q\ge100\) this follows from \((q-68)q>367\). Thus all \(q\ge72\) are excluded, including square \(q\).

## Finite arithmetic and scope

The companion program \(\texttt{absolute_scan.py}\) uses integer arithmetic on the even \(q\) from 2 through 70. For each \(q\) it determines the largest allowed \(s\) from both exterior-size inequalities, and loops over each integer \(p\) between the column Cauchy and the quotient upper bounds. For each \(p\) it computes the least permissible rank in each of the three spaces, imposing the trace, Cauchy and conjugate parity conditions when applicable. Every \(q\) from 20 through 70 violates the ambient rank bound. At \(q=20\), already 76 dimensions would be required while \(s\le73\). The largest surviving \(q\) is 18; this is a necessary-condition calculation and does not construct a corresponding graph. The result is a finite structural obstruction, not a proof of the registered Erdős 552(ii) Ramsey statement.
