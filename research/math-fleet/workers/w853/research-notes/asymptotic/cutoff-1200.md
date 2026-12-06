# Unrestricted distance-band minimum from order 1200

The minimum permanent is attained uniquely by the natural path distances at every \(n\ge1200\); the log gap is at least \(L/(256n^2)\), with \(L=\sum_d(f(d)-d)^2\). It suffices to handle \(1200\le n\le1500\). Write \(q=L/n^2\). Above .18 use the order-1000 ladder capacity-displacement-018.js. On \(.065\le q\le .20\) use natural-profile/perturbed-fourier-chains.md. The following strengthens the moving-minor estimate for \(q\le .065\).

## A switching inequality at the truncation depth

Use \(S=\operatorname{diag}(u)A(t)\operatorname{diag}(u)\); in the current parameter interval write \(n\min u\ge l\), \(n\max S_{ij}\le s\), and \(n\sum_j S_{ij}^2\le \sigma\). A matching on the retained rows and columns with one possible column \(x\) present and a second \(y\) absent has a unique edge \(i\mapsto x\). For each other retained row \(k\), exchange that edge and \(k\mapsto \pi(k)\) for \(i\mapsto\pi(k)\), \(k\mapsto y\). The inverse operation sums over the predecessor row \(i\), with \(k\) now the unique row mapping to \(y\). Including matchings of weight zero gives the exact double-count identity in which each original matching weight is multiplied by \(\sum_{k\ne i}S_{i,\pi(k)}S_{ky}\), and each new matching weight by the analogous reverse sum \(\sum_{i\ne k}S_{ix}S_{k,\pi'(i)}\). The latter is at most \(\sigma/n\) by Cauchy–Schwarz.

Each subset of \(j\) entries in a raw row or column has total at least \(\lfloor j^2/4\rfloor\), also after interpolation. Thus any \(m=n-r-1\) eligible entries sorted in increasing order have all prefix sums at least those of \(z_j=(l^2/n^2)\lfloor j/2\rfloor\), \(1\le j\le m\). The dot product of the two eligible lists in any matching is at least \(\sum_j z_j z_{m-j+1}\): order the two actual lists oppositely to minimize, then apply summation by parts to replace the increasing list by \(z\) against the nonnegative decreasing list, and do this in each order. Since \(\lfloor j/2\rfloor\ge(j-1)/2\), the original sum is at least \(l^4m(m-1)(m-2)/(24n^4)\). The two-edge identity gives a bound for the one-index minor exchange ratio
\[
 \Gamma_r\le \frac{24\sigma}{l^4(m/n)((m-1)/n)((m-2)/n)} .
\]
The transpose gives the row version. Use this at depth 180 and take its minimum with the existing common-child recursion at every smaller depth. Bound \(n\le1500\), \(n\ge1200\) in the adverse directions.

## Subtract incident entries before bounding the oscillation

Fix \(r-1\) omitted rows \(I\), \(r\) omitted columns \(J\), and one additional omitted row \(a\). Write \(M_r(a)\) for the omitted permanent divided by the full permanent, and
\[
 H_r(a)=M_r(a)-1-\sum_{j\in J}S_{aj}.
\]
Let \(2h_r/n\) bound the oscillation of this quantity with \(a\) free (or after transposition). For another row \(b\), expand each minor on the other's row. The difference \(\Delta H_r\) is \(\sum_{d\notin J}(S_{bd}-S_{ad})(M_{r+1}(d)-1)\), since the constant row-sum discrepancy is exactly the incident-entry difference already subtracted. The next omitted row set is \(I\cup\{a,b\}\). Split the child into its centered \(H_{r+1}\), its midpoint, and its recovered incident sum.

The centered term costs at most \(2(1-\alpha)h_{r+1}/n\), with \(\alpha\) the row and column overlap lower bound. The midpoint is at most \((K_{r+1}+(r+1)s)/n\) in absolute value and multiplies a sum of absolute size at most \(rs/n\). For the recovered entries first sum over all columns. The two distinguished rows give a difference of squared row norms, of absolute size at most \((\sigma-1)/n\). For each of the \(r-1\) other rows the two inner products are both in \([\alpha^2/n,\sigma/n]\), by Cauchy–Schwarz applied to the pointwise minimum for the lower bound. Removing the \(r\) columns again costs at most \(r(r+1)s^2/n^2\). Consequently
\[
 h_r\le (1-\alpha)h_{r+1}+
 \tfrac12\{(\sigma-1)+(r-1)(\sigma-\alpha^2)+rs[K_{r+1}+2(r+1)s]/n\}.
\]
Start at depth 12 with the ordinary one-index ratio estimate. Use the better of the two bounds at each lower depth. In the spatial expansion keep the centered fifth minor without incident subtraction; its half oscillation in these units is at most \(h_5+5s/2\).

For \(r=1\), the \(S_{ij}\)-weighted column mean of \(Q_{ij}-1-S_{ij}\) is \(-t_j=-\sum_i S_{ij}^2\), by Laplace expansion on column \(j\). The mean lies between the extrema, hence \(n|Z|\le 2h_1+s^2/n\) for the residual \(Z=Q-1-S+t_j-S_{ij}^2\). At either unmatched endpoint in the outer band sums one factor is the endpoint scale, so the product of the two factors is at most \(me/n^2\), where \(e\) bounds the scaled endpoint. The variation contributions still use their existing bounds.

With these substitutions the eight-interval calculation from cutoff-2000.md gives integrated adverse error at most 1.1018625 and endpoint gain at least 1.1288119. Their difference exceeds \(1/256\). The replay checks this with rational arithmetic. Run `node centered-switching-ledger.js natural-profile/profile.json` and `node natural-profile/perturbed-fourier-chains.js natural-profile/profile.json` from this directory. The finite gap in the unrestricted paper proof is now orders 21 through 1199. The original Lean theorem has no completed kernel verdict.
