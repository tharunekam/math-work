# How large a check tag must be to resolve independent coordinate swaps

Suppose a codeword indexed by \((i,j)\in[u]\times[v]\) has a primary value of the form \(a_i+b_j\) in an abelian group, possibly with a fixed scale factor on either coordinate. It may carry an additional check tag \(t_{ij}\in\{0,\ldots,L-1\}\), with arbitrary dependence on both indices. Use only selected cells \(E\), of total size \(n\), and require the final encoding to be injective on these cells. If its image is a Sidon set, then

\[
 n\le v+u\sqrt{(2L-1)v},\qquad
 n\le u+v\sqrt{(2L-1)u}.
\]

The bounds apply to a tuple containing both the primary coordinates and the tag, and to an additive integer encoding of that tuple. On a rectangle the two sums of primary coordinates are equal identically. If the tag sums also agree, no additive encoding distinguishes the two diagonals. For example, splitting the residues modulo 15 into coordinates modulo 3 and 5, the four indices \(0,1,6,10\) give the unordered coordinate pairs \(\{0,1\}\) in both factors for both diagonals \(0,1\) and \(6,10\). Any independent function of each coordinate, including its square, still gives the same coordinatewise sum.

Fix distinct rows \(i,i'\). The differences \(t_{ij}-t_{i'j}\) must be distinct over all columns belonging to both rows, since equality at columns \(j,j'\) makes the rectangle's tag sums agree. Each row pair therefore shares at most \(2L-1\) columns. Writing \(e_j\) for the number of selected cells in column \(j\), count common columns and apply Cauchy–Schwarz:

\[
 n^2/v-n\le\sum_j e_j(e_j-1)\le(2L-1)u(u-1).
\]

Solving this quadratic, or substituting the displayed upper bound, gives the first inequality. Exchanging rows and columns gives the second. With no check tag set \(L=1\) and recover the usual rectangle-free grid estimate. For tag values in any abelian group, the same proof uses the number of possible tag differences in place of \(2L-1\).

In particular, if the selected density is \(\eta=n/(uv)\) and \(\eta\min(u,v)\ge2\), then

\[
 2L-1\ \ge\ \frac{\eta^2}{4}\max(u,v).
\]

Thus inverse-polylogarithmic thinning of a grid whose two axes both have polynomial size in the overall scale cannot be repaired with tags from a polylogarithmic range. A code using several independent coordinate chunks is subject to the same bound for *each* grouping of its chunks into two axes. A genuinely coupled primary value can change the four primary sums and falls outside this calculation.

## Square coordinates with a bounded number of tags

Let \(I\subseteq\{1,\ldots,N\}\). Suppose an injective Sidon encoding uses \((n^2,t_n)\), or integer values \(D n^2+t_n\) with a fixed \(D\). If there are at most \(T\) distinct tags, then

\[
 |I|\le T N\exp\!\left(-c\frac{\log N}{\log\log N}\right)
\]

for an absolute \(c>0\) and sufficiently large \(N\). Indeed, among indices with a fixed tag, any nontrivial equality between two sums of squares gives an equality between sums of the encoded values. Each tag class therefore forms a Sidon subset of the first \(N\) squares. Apply the finite bound of Croot, Mao, Pohoata, Sheffer, and Yip to each class and sum. The same argument allows varying coefficients \(D_n\) when \(T\) bounds the number of distinct pairs \((D_n,t_n)\). Even with arbitrary thinning, a polylogarithmic number of pairs cannot retain an inverse-polylogarithmic fraction of the indices. [Croot et al., *A combinatorial large sieve for Sidon sets, distances, and norm forms*, Corollary 1.2](https://arxiv.org/abs/2606.17487)

For a small full-index example, the integer \(1{,}185{,}665\) has 16 unordered positive representations as two squares, all with indices at most 1,088. A tag restricted to \(0,\ldots,L-1\) must provide at least 16 distinct tag sums for these pairs, so \(L\ge9\). The exact count can be reproduced independently:

```python
from math import isqrt

m = 1_185_665
pairs = [(a, isqrt(m-a*a)) for a in range(1, isqrt(m//2)+1)
         if isqrt(m-a*a)**2 == m-a*a]
assert len(pairs) == 16 and max(b for a, b in pairs) == 1087
```
