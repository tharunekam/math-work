# Ordered weight profiles on cube graphs

Fix an order on the \(n\) axes. In direction \(i\) let the edge indicator have the form
\(f_i(x)=g_i(a,b)\), where \(a\) counts the ones before \(i\), \(b\) counts the ones after \(i\), and \(g_i\) is an arbitrary zero-one function. Each direction can have a different profile. In this note square-free means that no coordinate square has all four edges.

**Finite bound.** Let \(m=n-2\), \(n\ge 12\), \(0<\delta\le1\), and set
\[
 B=\left\lceil\max\{16/\delta^2,\ 6\sqrt{m/\delta}\}\right\rceil .
\]
Every square-free graph with ordered weight profiles has edge density
\[
 \rho \le \tfrac12+\tfrac12\bigl(\delta+(B+1)/n+2e^{-m/18}\bigr).
\]
Taking \(\delta=n^{-1/3}\) gives \(\rho\le 1/2+O(n^{-1/3})\).

## A pair of adjacent weight levels

Write \(D_{i,l}\) for the density of row \(i\) among the strings of weight \(l\) on the \(n-1\) other bits. Fix a total outside weight \(h\) with \(m/3\le h\le 2m/3\). Call direction \(i\) high at this level if \(D_{i,h}+D_{i,h+1}>1+\delta\).

Take a transverse bit \(j\) in a symmetric block of \(r\) coordinates of row \(i\), all before \(i\) or all after it. Under the uniform measure on level \(l\), let \(X\) count the ones in that block and \(u=l/(n-1)\). Symmetry gives
\(\mathbb E[f_i\mathbf 1_{\{x_j=1\}}]=\mathbb E[f_i X/r]\) and \(\mathbb E[X/r]=u\). The hypergeometric variance is at most \(r/4\), while \(\operatorname{Var}(f_i)\le1/4\). Conditioning on \(x_j=1\) changes \(D_{i,l}\) by at most \(1/(4u\sqrt r)\). Conditioning on zero costs at most \(1/(4(1-u)\sqrt r)\). For \(l=h,h+1\) the two denominators \(u,1-u\) are at least \(1/4\).

Sample the \(m\) bits outside \(i,j\) uniformly at weight \(h\). For a high \(i\), the endpoint with transverse bit zero and the endpoint with that bit one give parallel \(i\)-edges with expected indicators summing to more than \(1+\delta-2/\sqrt r\). Both edges therefore occur with probability greater than \(\delta/2\) whenever \(r\ge16/\delta^2\).

## Completing the outside assignment

Suppose \(i<j\) are high at the same level and that the number \(g=j-i-1\) of intermediate axes is at least \(B\), with axes numbered from one. Row \(i\)'s block after \(i\) and row \(j\)'s block before \(j\) each have at least \(g\) bits. For row \(i\), let \(A\) count the outside ones before \(i\). This count has mean \((i-1)h/m\) and variance at most \(m/4\). By Chebyshev's inequality its chance of deviating by more than \(\sqrt{m/\delta}\) is at most \(\delta/4\). There is a count \(a\) in this central interval giving both parallel \(i\)-edges. Those edges depend only on \(a\) and \(h\). For row \(j\) the same argument yields a suffix count \(c\) within \(\sqrt{m/\delta}\) of \((n-j)h/m\) giving both \(j\)-edges.

The required middle count \(h-a-c\) differs from \(gh/m\) by at most \(2\sqrt{m/\delta}\). As \(1/3\le h/m\le 2/3\) and \(g\ge6\sqrt{m/\delta}\), it lies between zero and \(g\). Choosing the three blocks with counts \(a,h-a-c,c\) realizes all four edges of one square. This contradiction bounds the number of high directions for each such \(h\) by \(B+1\).

Every other direction has \(D_{i,h}+D_{i,h+1}-1\le\delta\), and the summand is always at most one. If \(Y\sim\mathrm{Bin}(m,1/2)\), its chance of missing the stated central interval is at most \(2e^{-m/18}\) by Hoeffding's inequality. Including one extra fair bit gives \(\mathbb E[D_{i,Y}+D_{i,Y+1}]=2\mathbb E f_i\). Summing over \(i\) and averaging over \(Y\) gives the finite bound.

## A bounded number of arbitrary symmetry blocks

Suppose the other directions of each row are partitioned into at most \(L\) blocks and that the indicator depends only on the counts of ones in the blocks. The partitions, labels and functions may vary by row. For fixed \(L\), the limiting upper density of square-free graphs in this class is at most one half.

Indeed, an excess bounded below would give arbitrarily many directions of density greater than \(1/2+\varepsilon\) for some fixed \(\varepsilon>0\). For an earlier axis \(i\) and later axis \(j\), color their unordered pair with the ordered pair of block labels of \(j\) in row \(i\) and \(i\) in row \(j\). Finite Ramsey's theorem with \(L^2\) colors gives any fixed number \(k\) of high axes on which the color is constant, if the original number is sufficiently large. Freeze all other bits. Every chosen row now depends only on its prefix and suffix counts, because all earlier axes have the same block label and all later ones have the same block label. The finite bound applies on every frozen slice. The average of its density over the freezes is the mean density of the chosen rows, exceeding \(1/2+\varepsilon\). Taking \(k\) sufficiently large is a contradiction. Splitting a block by the sign of a row-specific center allows its count to use complemented bits as well. The same conclusion follows for vanishing mean approximation error by first restricting to a fixed-dimensional random coordinate subcube and using the union bound over its edges.
