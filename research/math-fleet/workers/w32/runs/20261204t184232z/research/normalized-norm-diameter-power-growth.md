# Bounded normalized norm diameter forces power growth of cross differences

Let \(K\) be a number field of degree \(D\), \(I\) a nonzero fractional ideal, and \(A,B\) two finite sets of the same positive size \(n\) in the additive group of \(K\). Assume \(A\) lies in one translate of \(I\). Choose an integer \(L\ge2\) such that
\[
 \max_{a,a'\in A}|N_{K/\mathbb Q}(a-a')|< L^D N(I).
 \tag{1}
\]
Then
\[
 |A-B|\ge n^{1+1/(L+1)}.
 \tag{2}
\]
There is no cardinality-density or field-degree hypothesis and no restriction on the shape of \(B\). The condition is symmetric in the two sets if it is instead imposed on \(B\). It holds for ordinary house-\(R\) integral masks when \(L>2R\). More generally, if every embedding of \(a\in A\) is within \(R_\sigma\) of a fixed center in its coordinate, it is enough that \(L>2(\prod_\sigma R_\sigma)^{1/D}/N(I)^{1/D}\). The norm condition (1) also accommodates split-coordinate reciprocal stretches.

The map \((a,a')\mapsto a+L a'\) on \(A^2\) is injective. In a collision with different first components the nonzero difference \(a_1-a_2\) belongs to \(L I\), hence its absolute norm is at least \(L^D N(I)\), contradicting (1). With equal first components equality of the other two follows in characteristic zero. Thus the \((L+1)\)-fold sumset of \(A\) contains at least \(n^2\) elements.

For completeness put \(K_0=|A-B|/n\). Choose a nonempty \(X\subseteq-B\) minimizing \(k=|X+A|/|X|\), so \(k\le K_0\). For any nonempty finite \(C=\{c_1,\ldots,c_h\}\) one has
\[
 |X+A+C|\le k |X+C|.
\]
Indeed, put \(X_i=\{x\in X:x+c_i\notin X+\{c_1,\ldots,c_{i-1}\}\}\). Then \(|X+C|=\sum_i|X_i|\). The number of new elements when adding \(X+A+c_i\) is at most \(|X+A|-|(X\setminus X_i)+A|\), since the latter portion shifted by \(c_i\) was already present. By minimality of \(X\) this is at most \(k|X_i|\), including the empty-complement case. Summing proves the bound. Iterating it shows \(|jA|\le |X+jA|\le k^j |X|\le K_0^j n\) for every positive integer \(j\), where \(jA\) in this display denotes the \(j\)-fold sumset. Taking \(j=L+1\) proves (2). This is Petridis's elementary proof of the Plünnecke bound applied to the two different colors. https://arxiv.org/abs/1101.3507

A logarithmic variant is useful when \(L\) grows. If \(2^t\ge L\), the same argument makes \(A-2^t\!\cdot A\) have cardinal \(n^2\), where the dot denotes a scalar dilation. The Ruzsa triangle inequality gives \(|A-2\!\cdot A|\le |X+A|\,|X+2A|/|X|\le K_0^3n\), since \(2\!\cdot A\subseteq 2A\). Iterating the triangle inequality through the successive dilates \(A,2\!\cdot A,\ldots,2^t\!\cdot A\), all of size \(n\), yields \(|A-2^t\!\cdot A|\le n K_0^{3t}\). Thus in (2) one may improve the denominator to \(\min(L+1,3\lceil\log_2 L\rceil)\). The triangle inequality used here is \(|P-Q||Y|\le|P-Y||Y-Q|\), proved by selecting one witness \(p_u-q_u=u\) per \(u\in P-Q\) and injecting \((u,y)\mapsto(p_u-y,y-q_u)\).

## Consequence for actual distances

Suppose \(K/F\) is quadratic with a physical real place becoming complex, and \(A,B\) are disjoint. Let \(M\) be the maximum, over all norms represented by \(A-B\), of the number of **distinct difference vectors** \(w\in A-B\) having that norm. The physical embedding distinguishes these relative norm values, and relative norm is squared physical distance. With \(H=\min(L+1,3\lceil\log_2 L\rceil)\), the full actual cross palette therefore has cardinal
\[
 |\Delta(A,B)|\ge n^{1+1/H}/M.
\]
In particular any purported small palette in a bounded normalized diameter family requires a fiber of polynomial size in \(n\). If all those fibers have \(M=n^{o(1)}\) and \(L\) is bounded, then the palette exceeds \(n^{1+\epsilon}\) for some fixed \(\epsilon>0\) and all sufficiently large \(n\). The estimate also applies to the CM families with \(M=\exp(o(d))\) and \(\log n\ge c d\), where \(d=[F:\mathbb Q]\). The latter fiber estimate follows, for example, in bounded normalized windows when the number of split base primes of each bounded norm is \(o(d)\), as follows.

For \(A,B\subset I\) after a common translation, assume the absolute norms of differences satisfy \(|N_{K/\mathbb Q} w|/N(I)\le C^d\), with fixed \(C>1\). If \(\delta=N_{K/F}w\), put \(J=N_{K/F}I\) and \(\mathfrak a=(\delta)/J\), an integral \(F\)-ideal of absolute norm at most \(C^d\). At each split prime \(p\), the exponents over \(p\) in \((w)I^{-1}\) have \(1+v_p(\mathfrak a)\) allocations. All nonsplit allocations are unique if allowed. For each chosen ideal the number of elements of exact norm is at most \(w_K\) in a CM field, by the relative norm-one unit group being torsion. Thus
\[
 M\le w_K\prod_{p\ \mathrm{split}}(1+v_p(\mathfrak a)).
\]
For any fixed \(B_0>1\), there are \(k=o(d)\) split primes of norm \(\le B_0\) under the stated hypothesis. Their log product is at most \(k\log(1+d\log C/(k\log2))=o(d)\) by concavity, interpreted as zero if \(k=0\). For the larger primes the log product is at most \((\log2)d\log C/\log B_0\), since \(1+e\le2^e\). Let \(B_0\to\infty\). As \(\log w_K=o(d)\), one obtains \(M=\exp(o(d))\), uniformly over the realized values. This deduction includes sparse masks satisfying \(\log n\ge c d\); no volume or asymptotic occupancy estimate is needed. Sparse cardinalities with \(\log n=o(d)\) need a stronger fiber estimate to reach the same conclusion.