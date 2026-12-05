# Ordered weight profiles on cube graphs

Fix an order on the \(n\) axes. In direction \(i\) let the indicator
\(f_i(x)=g_i(a,b)\) depend arbitrarily on the number \(a\) of ones
before \(i\) and the number \(b\) after it. Write \(p_i=\mathbb E f_i\).
A square-free graph has no coordinate face with four present edges.

**Finite bound.** If \(I\) is any set of directions having ordered
weight profiles in a square-free graph on \(Q_n\), then
\[
 \sum_{i\in I}(p_i-1/2)_+\le 10\sqrt n+8 .
\]
In particular, when all rows have this form the density is at most
\(1/2+10/\sqrt n+8/n\). In any dimension the number of such rows
exceeding \(1/2+\varepsilon\) is at most \((18/\varepsilon)^2\).

## A pair of adjacent weight levels

Take \(n\ge12\) and \(m=n-2\). Write \(D_{i,l}\) for the density of row \(i\) among the strings of weight \(l\) on the \(n-1\) other bits. Fix a total outside weight \(h\) with \(m/3\le h\le 2m/3\). For \(0<\delta<1\), call direction \(i\in I\) high at this level if \(D_{i,h}+D_{i,h+1}>1+\delta\).

Take a transverse bit \(j\) in a symmetric block of \(r\) coordinates of row \(i\), all before \(i\) or all after it. Under the uniform measure on level \(l\), let \(X\) count the ones in that block and \(u=l/(n-1)\). Symmetry gives
\(\mathbb E[f_i\mathbf 1_{\{x_j=1\}}]=\mathbb E[f_i X/r]\) and \(\mathbb E[X/r]=u\). The hypergeometric variance is at most \(r/4\), while \(\operatorname{Var}(f_i)\le1/4\). Conditioning on \(x_j=1\) changes \(D_{i,l}\) by at most \(1/(4u\sqrt r)\). Conditioning on zero costs at most \(1/(4(1-u)\sqrt r)\). For \(l=h,h+1\) the two denominators \(u,1-u\) are at least \(1/4\).

Sample the \(m\) bits outside \(i,j\) uniformly at weight \(h\). For a high \(i\), the endpoint with transverse bit zero and the endpoint with that bit one give parallel \(i\)-edges with expected indicators summing to more than \(1+\delta-2/\sqrt r\). Both edges therefore occur with probability greater than \(\delta/2\) whenever \(r\ge16/\delta^2\).

## Completing the outside assignment

Suppose \(i<j\) are high at the same level and that the number \(g=j-i-1\) of intermediate axes is at least
\[
 B(\delta)=\left\lceil\max\{16/\delta^2,6\sqrt{m/\delta}\}\right\rceil ,
\]
with axes numbered from one. Row \(i\)'s block after \(i\) and row \(j\)'s block before \(j\) each have at least \(g\) bits. For row \(i\), let \(A\) count the outside ones before \(i\). This count has mean \((i-1)h/m\) and variance at most \(m/4\). By Chebyshev's inequality its chance of deviating by more than \(\sqrt{m/\delta}\) is at most \(\delta/4\). There is a count \(a\) in this central interval giving both parallel \(i\)-edges. Those edges depend only on \(a\) and \(h\). For row \(j\) the same argument yields a suffix count \(c\) within \(\sqrt{m/\delta}\) of \((n-j)h/m\) giving both \(j\)-edges.

The required middle count \(h-a-c\) differs from \(gh/m\) by at most \(2\sqrt{m/\delta}\). As \(1/3\le h/m\le 2/3\) and \(g\ge6\sqrt{m/\delta}\), it lies between zero and \(g\). Choosing the three blocks with counts \(a,h-a-c,c\) realizes all four edges of one square. This contradiction bounds the number of high directions for each such \(h\) by \(B(\delta)+1\).

For a central \(h\), set \(d_i(h)=D_{i,h}+D_{i,h+1}-1\) and
\(N_h(\delta)=|\{i\in I:d_i(h)>\delta\}|\). The preceding bound
gives, for \(0<\delta<1\),
\[
 N_h(\delta)\le \min\{n,16/\delta^2\}+6\sqrt{m/\delta}+2 .
\]
Since \(d_i(h)\le1\), integrate over \(\delta\) to obtain
\[
 \sum_{i\in I}d_i(h)_+
 =\int_0^1 N_h(\delta)\,d\delta\le8\sqrt n+12\sqrt m+2 .
\]
For the first term, integrating \(\min\{n,16/\delta^2\}\) over
the entire positive half-line gives \(8\sqrt n\) by splitting at
\(4/\sqrt n\).

If \(Y\sim\mathrm{Bin}(m,1/2)\), Chebyshev's inequality gives
\(\Pr(|Y-m/2|>m/6)\le9/m\). The exceptional levels add at most
\(9n/m\le11\) to the expectation because each positive part is
at most one. Adding an independent fair bit gives
\(\mathbb E[d_i(Y)]=2p_i-1\). By Jensen's inequality,
\(2\sum_{i\in I}(p_i-1/2)_+\le20\sqrt n+13\).
The trivial \(n/2\) bound covers \(n<12\).

If \(k\) directions of the prescribed type have density above
\(1/2+\varepsilon\), retain just these axes and freeze all other bits.
Every frozen slice has ordered weight profiles because frozen counts
add constants. The original sum of excesses on those \(k\) axes
is bounded by the expected sum of the positive excesses on the
slices. Therefore \(k\varepsilon<10\sqrt k+8\le18\sqrt k\)
for \(k>0\), proving the claimed bound independent of dimension.

## A bounded number of arbitrary symmetry blocks

Suppose the other directions of each considered row are partitioned
into at most \(L\) blocks, and the row depends only on the counts of
ones in those blocks. The partitions, labels and functions may vary
by row. The number of these directions with \(p_i>1/2+\varepsilon\)
is less than \(R_2(L^2,k)\), with
\(k=1+\lceil(18/\varepsilon)^2\rceil\) and \(R_2\) the ordinary
finite multicolor Ramsey number for pairs.

For \(i<j\), color their pair by the block label of \(j\) in row
\(i\) and the block label of \(i\) in row \(j\). If enough high axes
exist, a set of \(k\) high axes has a constant pair color. Freeze all
other bits. Each chosen row now depends only on its prefix and suffix
counts, because all earlier axes have the same block label and all
later ones have the same block label. The mean density of the
chosen directions exceeds \(1/2+\varepsilon\), while the finite bound
on every frozen slice gives mean density at most
\(1/2+(10\sqrt k+8)/k\). This contradicts the choice of \(k\).
Splitting each block according to the sign of a row-specific center
allows its count to use complemented bits as well.

For fixed \(L\) the limiting upper density is therefore at most
one half. This remains true under vanishing mean approximation error
by such profiles. Indeed, on a uniform random \(k\)-dimensional
coordinate face the probability of any disagreeing edge is at most
\(k2^{k-1}\) times the mean error. For fixed \(k\) this tends to
zero. All other sampled faces are square-free and have the required
\(L\)-block representation. Their density is bounded by the exact
finite result at dimension \(k\). The expected face density is the
original graph density. Let the ambient dimension and then \(k\)
tend to infinity.

The accompanying *ordered_weight_profiles.py* replays the conditioning
bound and the three-interval square construction. Its output is
recorded in *ordered_weight_profiles.txt*.
