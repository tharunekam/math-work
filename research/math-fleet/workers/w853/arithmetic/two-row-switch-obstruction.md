# A limitation of Jensen after switching disjoint row pairs

Write \(P_0=\operatorname{per}D,\ D_{ij}=|i-j|\) on \(0,\ldots,n-1\), and \(A=f(D)\) for the permutation \(f\) that exchanges bands 1 and 2 and fixes every other band. For any partition \(\mathcal B\) of the rows into singletons and pairs, condition on the unordered sets of columns matched to its blocks under the natural derangement law. If \(S\) is the image of \(R\in\mathcal B\), put
\[
 q_R(S)=\operatorname{per} A[R,S]/\operatorname{per}D[R,S].
\]
The ratio is required only on positive natural mass. Let \(J_{\mathcal B}=\sum_{R\in\mathcal B}\mathbb E_0\log q_R(S)\). Conditioning factors the local matchings, so Jensen gives \(\log(\operatorname{per} A/P_0)\ge J_{\mathcal B}\).

**Theorem.** There are absolute \(c>0,N\) such that for all \(n\ge N\), uniformly in the partition,
\[
                   J_{\mathcal B}\ \le -c\sqrt{\log n}/n^2 .
\]
Thus even optimizing unrestricted pair positions and allowing singletons cannot prove the band \(1,2\) comparison by this conditional Jensen lower bound. The signs of the actual permanent gains do not enter the proof.

## Natural minor estimates

Let \(C_{R,S}=\operatorname{per}D[R^c,S^c]\). For \(r=1,2\) and all \(|R|=|S|=r\), uniformly for \(n\ge32\),
\[
                 c_rn^{-2r}\le C_{R,S}/P_0\le C_r n^{-2r}.
\]
For the upper estimate, inside a submatrix with at most three deleted rows and columns insert an omitted row \(i\) and column \(j\) by replacing \(u\to\sigma(u)\) by \(u\to j,\ i\to\sigma(u)\). Among at least \(n-4\) available rows, at most \(n/2+2\) violate one of the distance lower bounds \(n/8\) on the two added edges. The gain in weight is at least \(n/64\) for each good choice and the output uniquely determines \(u\). Thus each child permanent is at most \(256/n^2\) times its parent; iterate \(r\) times.

For the lower estimate fix \(R\). If deleted column sets \(S,S'\) differ by moving one column, expand both minors along their differing included column. All summands use the same child minors, each at most \(256 C_{R,S}/n^2\). Each difference of natural entries is at most \(n\); there are at most \(n\) summands. Thus \(C_{R,S'}\le257 C_{R,S}\). Any prescribed deleted column set can be reached from any other in at most \(r\) moves. The row-set expansion \(P_0=\sum_T\operatorname{per}D[R,T]\,C_{R,T}\), with at most \(\binom nr\) terms and small permanent at most \(r! n^r\), now gives the lower estimate.

## Mean relative change

Put \(\Delta=A-D\), which is \(+1\) on distance one, \(-1\) on distance two, and zero elsewhere. For a given block \(R\), its image-set mass is \(\operatorname{per}D[R,S]C_{R,S}/P_0\). Expand the block permanent difference before summing. Single insertions over all blocks together give \(\sum_{ij}\Delta_{ij}C_{\{i\},\{j\}}/P_0=2(F_1-F_2)/P_0\), where \(F_d=\sum_{i<n-d}C_{\{i\},\{i+d\}}\). The identity follows by expanding the other row in a two-row block, or directly by completing each chosen edge in the other rows.

Adjacent omitted columns at fixed omitted row have cofactor difference \(O(P_0/n^3)\): in their common-child expansion the entry differences are at most one, and every depth-two minor is \(O(P_0/n^4)\). Pair the \(n-2\) shared starts in \(F_1,F_2\); the remaining single cofactor is \(O(P_0/n^2)\). Hence \(|F_1-F_2|=O(P_0/n^2)\). Double perturbations appear only within pairs of rows. Each row has at most four changed cells, so each pair contributes in absolute value at most 16 depth-two minors. Together this proves
\[
                  \sum_{R\in\mathcal B}\mathbb E_0(q_R-1)=O(n^{-2}).
\]

## Mean square relative change

A singleton contributes at least \(c/n^2\) to \(\mathbb E_0(q_R-1)^2\): take any column at distance one. For a pair at indices separated by \(l\ge1\), choose an anchor \(a\) and a changed column \(j\) at distance one or two from it which is unchanged in the other row \(b\). For \(l\ge5\), any column at distance one from \(a\) works. For \(l\le4\), take two steps outwards from either end of the ordered pair, choosing an end for which this column exists; one such end exists for \(n\ge32\).

Use column sets \(\{j,k\}\) with both entries at \(k\) unchanged. Put \(M=\operatorname{per}D[\{a,b\},\{j,k\}]\). The block permanent difference is exactly \(+\!|b-k|\) or \(-\!|b-k|\). By the uniform depth-two lower bound, the contribution of this column set to the mean square is at least \(c |b-k|^2/(n^4 M)\).

First take all \(k\) with both distances to the rows at least \(n/8\). There are at least \(n/2-2\) such columns. We have \(M\le 2n+(l+2)n\le5ln\) and \(|b-k|\ge n/8\). Before dividing by \(n^4\), the sum of \(|b-k|^2/M\) on these columns is at least \(c n^2/l\).

For \(l\) large, also take one \(k\) at each distance \(t=5,\ldots,\lfloor l/4\rfloor\) from the anchor. At least one side of the anchor has room for all these choices. Both rows have unchanged entries at \(k\), \(|b-k|\ge3l/4\), and \(M\le2(5l/4)+t(l+2)\le Ctl\). These columns give a lower bound \(c l\log l\) before dividing by \(n^4\). We use the maximum of the two lower bounds, which permits overlapping choices. If \(l<\sqrt n\), the first alone is at least \(n^{3/2}\). Otherwise their geometric mean is at least \(c n\sqrt{\log n}\). Thus each pair contributes at least \(c\sqrt{\log n}/n^3\) for all large \(n\).

Every partition contains either at least \(n/2\) singletons or at least \(n/4\) pairs (allowing equality). The mean squares therefore sum to at least \(c\sqrt{\log n}/n^2\). For each positive block mass, \(0<q_R\le4\), since each positive entry ratio is in \([1/2,2]\). Taylor's inequality \(\log x\le x-1-(x-1)^2/32\) on \(0<x\le4\) now proves the theorem.

## Finite comparison with two contiguous halves

The separate row-partition-check.js computes, at \(n=8,11,14,16,17\), certified enclosures for the **maximum** singleton/pair score using weighted matching on row subsets; each upper endpoint for the \(1,2\) swap is negative. It also tests the two contiguous halves instead. For a positive small-permanent ratio \(x\), the elementary lower bound \(1-1/x\) already proves all 258 transpositions \(d<e,\ d+e<n\) at \(11\le n\le17\) with this half split. In the tested low blocks (all permutations of the first five bands at \(n=11,\ldots,14\), or first four at \(n=15,\ldots,17\)), seven instances at \(n=11,12\) fail that crude test. Every instance passes the stronger rational lower bound: with \(z=(x-1)/(x+1)\), use \(2z\) for \(z\ge0\) and \(2z+2z^3/(3(1-z^2))\) otherwise. This follows termwise from the series for \(2\operatorname{atanh}z\). The finite half-split successes do not prove a uniform half-split theorem.
