# The actual innermost band exchange for all orders n ≥ 110

Let \(D_{ij}=|i-j|\) on \(0\le i,j<n\). Let \(\Delta_{ij}\) equal 1 at distance one, \(-1\) at distance two, and 0 elsewhere. For every \(n\ge110\),
\[
                       \operatorname{per}(D+\Delta)>\operatorname{per}(D).
\]
The proof concerns the original untruncated distances. It uses the natural midpoint cofactor identity (56aea505718198a9f14815c610ea74aea7e97df8). The accompanying rational checker establishes every numerical inequality in the proof for the single threshold \(N=110\). Checks in the range \(n<110\) are separate.

## Normalization and deleted minors

Write \(A(t)=(D+t\Delta)/n,\ 0\le t\le1\). Its entries belong to \([0,1]\), and its off-diagonal entries are positive. Let \(P_r\) stand for the permanent of any square submatrix after deleting \(r\) row and \(r\) column indices. All such minors used here are positive: each row and column of the retained square has at most one zero, and its order is at least two. Let \(C_{ij}\) be the codimension-one permanents, \(F_d=\sum_{i<n-d} C_{i,i+d}\), and \(C_* = C_{0,1}(0)=C_{n-2,n-1}(0)\). A subscript 0 or argument 0 on any other minor means evaluation at \(t=0\). Symmetry and differentiation give
\[
             (\operatorname{per}A)'(t)=2(F_1(t)-F_2(t))/n.
\]
At \(t=0\), the natural midpoint identity gives \(F_1(0)-F_2(0)\ge C_*\); the homogeneous rescaling of all cofactors does not change this inequality.

We will use two uniform constants. \(G_r\) bounds the ratio of two \(P_r\) when one deleted row index or one deleted column index is replaced. \(L_r\) bounds the sum of all cofactors in any fixed row or column of a \(P_r\), divided by \(P_r\). The table is valid simultaneously for every \(t\in[0,1]\), \(n\ge110\).
\[
\begin{array}{c|rrrrrrrr}
 r&1&2&3&4&5&6&7&8\\\hline
 G_r&3.62&3.80&4.01&4.28&4.68&5.43&7.17&12.34\\
 L_r&6.45&6.78&7.16&7.64&8.33&9.56&12.30&-
\end{array}
\]
In particular each one-row/one-column subminor of a \(P_r\) is at most \(G_{r+1}L_r P_r/(n-r)\): its ratio to every cofactor in the same expansion is at most \(G_{r+1}\).

### Proving the last ratio

For a square submatrix of size \(m=n-8\), fix a missing row \(i\) and column \(j\) of a one-step cofactor. From a positive matching \(\sigma\) in that cofactor insert edges \(i\to\sigma(k),k\to j\) in place of \(k\to\sigma(k)\), over its \(m-1\) rows. The weight multiplier is at least \(A_{i,\sigma(k)}A_{k,j}\), because the old entry is at most 1. The sum of these multipliers is uniformly bounded below by reversed rearrangement. In any retained row or column its \(h\)th smallest entry, with \(h\) starting at 1, is at least \(\max(0,h-2)/(2n)\). Indeed this holds for the full two-sided infinite sequence of distances, which has one zero and at most two copies of each positive integer. The first four positive weights after interpolation have two copies each of \(1+t,2-t\) in either order, with the larger at least \(3/2\). Restricting the row/column cannot decrease a given order statistic. Summing the products of these lower bounds in reversed order gives
\[
       I_n=\frac{(n-12)((n-12)^2-1)}{24n^2}.
\]
For \(m-1\) factors this is the identity \(\sum_{s=1}^{m-5}s(m-4-s)=(m-4)((m-4)^2-1)/6\). A reinserted full matching determines the original matching and \(k\); thus \(P_8\) is at least \(I_n\) times any one-step cofactor.

The positive part of any difference of two normalized rows has sum at most \(n/3+8/n\). For the unperturbed rows \(i<j,\ d=j-i\), the positive part of \(|i-x|-|j-x|\) is nondecreasing over spatial \(x\). Its sum at \(0,\ldots,n-1\) is at most its integral over \([0,n]\), namely \(d(n-j)+d^2/4\le dn-3d^2/4\le n^2/3\). Reverse the interval for the other row order. The changes at distances one and two add at most \(8/n\) after normalization. Expanding along an exchanged row therefore gives \(G_8\le1+(n/3+8/n)/I_n\). The right side decreases for \(n\ge N\), as one sees by dividing numerator and denominator by \(n\). The checker verifies the displayed table entry at \(N\).

### Recursing down the codimensions

In a row exchange the two permanents have the form \(\sum_l A_{i,l}w_l,\ \sum_l A_{j,l}w_l\) over the \(n-r\) remaining columns. The same weights occur in both expansions and have ratio at most \(\Gamma=G_{r+1}\). Normalize their minimum to 1. We prove the row-replacement bound \(K=G_r\). For the unperturbed numerator the distance as a function of \(i\) is convex, hence its sum is bounded by the maximum of the two endpoint sums. After reflection the maximizing endpoint has coordinate zero. On the normalized unit interval write \(f(x)=x-K|x-u|\), with \(u=j/n\) in this orientation. Then
\[
 \int_0^1 f =(1-K)/2+Ku-Ku^2,\qquad
 \int_0^1 f_+\le Ku^2/(K^2-1).
\]
The second inequality integrates the full positive triangle of the piecewise affine function, allowing it to extend beyond 1. Thus the upper integral for weights in \([1,\Gamma]\) is at most
\[
    (1-K)/2+\frac{K(K^2-1)}{4(K^2-\Gamma)}
\]
when \(K^2>\Gamma\), by maximizing the resulting quadratic over \(u\). For the grid sums, the left Riemann error for \(f\) is at most \((K+1)/n\) by its Lipschitz constant, and for \(f_+\) at most \(2/n\) by total variation. Fill the \(r\) missing positions with weight 1 for this comparison and then remove them, which costs at most \(rK/n\) since \(f\ge-K\). The two perturbed rows cost at most \(4\Gamma(1+K)/n^2\) in the averaged expression. It is enough that
\[
 (1-K)/2+\frac{K(K^2-1)}{4(K^2-\Gamma)}
 +\frac{K+1+2(\Gamma-1)+rK}{N}
 +\frac{4\Gamma(1+K)}{N^2}\le0.
\]

For the unweighted-sum bound use \(f(x)=1-V|x-u|\), \(V=L_r\). Its integral is at most \(1-V/4\), its positive integral at most \(1/V\); its Lipschitz constant is \(V\), positive-part variation at most 2. The same reasoning gives the sufficient test
\[
 1-V/4+(\Gamma-1)/V+
 \frac{V+2(\Gamma-1)+rV}{N}+\frac{4\Gamma V}{N^2}\le0.
\]
The checker verifies these two rational tests at every \(r=7,\ldots,1\). The column bounds follow from transposition.

## The minor variation along the interpolation

For any fixed \(P_r,\ 1\le r\le3\), let
\[
 h_r=\frac{G_{r+1}L_r}{n(n-r)}
 \left[2+4r+2L_{r+1}\left(1+\frac{4G_{r+2}}{n-r-1}\right)\right].
\]
Then \(|(\log P_r)'|\le h_r\). In fact its derivative is the signed sum of the short-band cofactors times \(1/n\). For each remaining row pair its two forward candidate columns at distances 1 and 2, and likewise its two backward candidates. At most \(2+4r\) surviving cofactors are unpaired: there are two boundary exceptions, and each deleted column can break at most four pairs. In each complete pair, expanding the difference of the two cofactors along the exchanged column gives weights \(A_{k,j+1}-A_{k,j}\) on a common family of codimension-\((r+2)\) minors. Their absolute values are at most \(1/n\) except for at most four positions with bound \(2/n\) (the two 0-to-1 and two 2-to-3 transitions). Each exceptional shared minor is at most \(G_{r+2}/(n-r-1)\) times the sum of that family. The sum is at most \(L_{r+1}\) times either cofactor by its one-step expansion. There are at most \(2(n-r)\) complete pairs. Bounding each cofactor by \(G_{r+1}L_r P_r/(n-r)\) proves the assertion.

For convenience use \(e_r=h_r(N)/(1-h_r(N))\). The rational checks give \(e_1<0.046137,\ e_2<0.064851,\ e_3<0.090823\). Thus
\[
           |P_r(t)-P_r(0)|\le t e_r P_r(0).
\]
This follows from \(e^{th}-1\le th/(1-h)\) for \(0\le t\le1,\ h<1\). The denominators improve for \(n\ge N\).

## Pairing the two sides of a column gap

For \(j=0,\ldots,n-2\), combine the left cofactor difference \(C_{j-1,j}-C_{j-1,j+1}\) when \(j\ge1\) and the right difference \(C_{j+2,j+1}-C_{j+2,j}\) when \(j\le n-3\). Denote the sum by \(B_j(t)\). Then
\[
 2(F_1-F_2)=C_{0,1}+C_{n-2,n-1}+\sum_j B_j.
\]
For \(1\le j\le n-3\), put \(u=j-1,\ v=j+2,\ d_k=A_{k,j+1}-A_{k,j}\), and \(w_l=A_{v,l}-A_{u,l}\). Let \(Q\) delete rows \(u,v\) and columns \(j,j+1\). Let \(R_{kl}\) further delete row \(k\notin\{u,v\}\) and column \(l\notin\{j,j+1\}\). Expanding the two differences along their changed column and then their changed row gives the exact identity
\[
   B_j(t)=2(a-b)Q(t)+\sum_{k,l}d_k(t)w_l(t)R_{kl}(t),
 \qquad a=(1+t)/n,\ b=(2-t)/n.
\]
The coefficient of \(Q\) comes from the two omitted row indices explicitly: \(d_v=a-b,\ d_u=b-a\).

Write \(C=C_{u,j}(0)\), \(p=G_3/(n-2)\), and \(S=\sum_{k,l}R_{kl}(0)\le L_1L_2 C\), by two unweighted-sum bounds. With \(k\) fixed, any one \(R_{kl}(0)\) is at most \(p\) times its row sum; a corresponding bound holds in any column. Consequently a sum weighted by nonnegative fixed vectors \(f_k,g_l\) is at most \(p^2\|f\|_1\|g\|_1 S\), or at most \(p\|f\|_1S\) with just one vector.

At \(t=0,\ |nd_k|\le1,\ |nw_l|\le3\). On the permitted indices the change \(h_k=n(d_k(t)-d_k(0))/t\) has entries \(+1\) at \(j-2,j\) and \(-1\) at \(j+1,j+3\), omitting out-of-range indices. The change \(z_l=n(w_l(t)-w_l(0))/t\) has entries \(+1\) at \(j-3,j+3\) and \(-1\) at \(j-2,j+4\). Both have absolute sum at most 4.

If these supports lie within the interval, use signed cancellation in each single-change term. For \(h\), pair \(j-2\) with \(j+3\) and \(j\) with \(j+1\), with total shift length 6. For \(z\) the two shifts have total length 2. At \(t=0\), moving a deleted row/column of \(R_{kl}\) by \(d\) changes that permanent in absolute value by at most \((d/n)L_3\) times either of the two minors. Expand along the changed row/column and use the unperturbed distance Lipschitz bound. Accordingly the single-change terms, after multiplication by \(n^2/t\), have total absolute value at most \((3\cdot6+2)L_3 p S/n\). The product of both changes costs at most \(16p^2 S\). At the at most six gaps where a support is truncated we may additionally allow \(16pS\) for the single-change terms, by their absolute sums. This count is conservative: only \(j=1,2,n-4,n-3\) can truncate them.

To replace \(R(t)\) by \(R(0)\), use the relative bound \(te_3\) and \(\sum_{kl}n^2|d_k(t)w_l(t)|R_{kl}(0)\le (3+16p+16p^2)S\). Finally \(2(a-b)\ge-2/n\) and its increase is nonnegative. Its loss relative to the natural value is at most \(2t e_2 Q(0)/n\), with \(Q(0)\le G_2L_1 C/(n-1)\). Together this bounds the loss per interior gap by
\[
 B_j(0)-B_j(t)\le\frac{t C}{n^2}
  \left[L_1L_2\,c+\frac{2ne_2G_2L_1}{n-1}\right],
\quad
 c=e_3(3+16p+16p^2)+\frac{20L_3p}{n}+16p^2,
\]
with an additional \(16tL_1L_2pC/n^2\) at at most six gaps. We use \(C\le G_1^2 C_*\), changing at most one deleted row and one deleted column.

At each of the two boundary gaps just one column-difference expansion remains, with a sum of codimension-two minors bounded at \(t=0\) by \(L_1 C_{2,1}(0)\) after reflection. The natural column difference has absolute value at most \(1/n\); its change has total absolute sum at most \(8t/n\). The relative minor variation and the same single-index ratio thus give total loss over the two gaps at most
\[
 \frac{2tL_1}{n}\left(e_2+(1+e_2)\frac{8G_2}{n-1}\right)
       (1+2L_1/n)\,C_* .
\]
Here \(C_{2,1}(0)\le(1+2L_1/n)C_*\) follows by expanding the row replacement \(0\leftrightarrow2\) and applying the natural Lipschitz bound. The two explicit endpoint cofactors lose at most \(2te_1 C_*\).

## Final bound

All terms have a factor \(t\). Sum over at most \(n\) interior gaps, add the six exceptional allowances, boundary and endpoint terms, and integrate over \(t\in[0,1]\). Relative to \(2C_*\) the integrated loss is at most
\[
\begin{split}
 e_1/2+\tfrac14\bigg[
 &G_1^2\left(\frac{L_1L_2 c}{n}+\frac{2e_2G_2L_1}{n-1}\right)
 +\frac{96G_1^2L_1L_2p}{n^2}\\
 &+\frac{2L_1}{n}
  \left(e_2+(1+e_2)\frac{8G_2}{n-1}\right)(1+2L_1/n)\bigg].
\end{split}
\]
Every displayed term is bounded above by its value at \(n=N\). Exact rational evaluation gives a loss below \(0.692104353<0.70\). The natural baseline \(2(F_1(0)-F_2(0))\) is at least \(2C_*\). Its integrated perturbed value is therefore strictly positive, proving the asserted endpoint comparison.
