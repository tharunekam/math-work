# Unrestricted permanent comparison in orders 220 through 259

For \(220\le n\le259\), all permutations \(f\) of the positive Toeplitz distance labels satisfy \(\log(\operatorname{per}A/\operatorname{per}D)\ge q/256\), with \(q=n^{-2}\sum_d(f(d)-d)^2\). This proof extends cutoff-260.md. The small range gains a genuinely bivariate coefficient bound, documented in bivariate-wick-bounds.md. The medium range uses a signed first-order estimate and exact finite path geometry for the higher entry moments.

## A transport bound for the diagonal moments of actual rows

Write \(b_i=nu_i\) for the perturbed symmetric scale, let \(u=b_i b_j\) at a site \(j\) of distance \(d=|i-j|\) from the fixed row \(i\), and \(k=f(d)\). An actual scaled entry of \(B=J-S\) in units of \(1/n\) is \(z=1-uk/n\); write \(x=1-ud/n\) for its regular part. For a power \(p\ge3\), applying Taylor's formula to \(\phi(x)=|x|^p\) in this displacement gives exactly
\[
 |z|^p=|x|^p-\frac pn(k-d)u\,x|x|^{p-2}
       +\frac{(k-d)^2}{n^2}u^2 H_p(x,z),
\quad
 H_p(x,z)=\frac{|z|^p-|x|^p-px|x|^{p-2}(z-x)}{(z-x)^2}.
\]
The continuous diagonal value is \(p(p-1)|x|^{p-2}/2\). The function \(H_p\) is nonnegative and jointly convex in \(x,z\): its integral expression is \(p(p-1)\int_0^1(1-t)|(1-t)x+tz|^{p-2}\,dt\).

For the linear term put \(W_d=\sum_{|i-j|=d}u\,x|x|^{p-2}\). The nonnegative displacement prefixes \(P_d\) give \(-\sum\delta_d W_d=\sum P_d(W_{d+1}-W_d)\). On a surviving side increasing \(d\) with fixed \(u\) never increases \(u\,x|x|^{p-2}\). At fixed \(d\) its derivative in \(u\) equals \(|x|^{p-2}[p x-(p-1)]\). For \(x\in[1-K,1]\) this has absolute value at most
\[
 C_p=\max(1,(K-1)_+^{p-2}(pK-1)),\qquad K=1.724v_+^2 .
\]
On the nonnegative part, the sole possible interior maximum of the negative branch is at \((p-2)/p\) and has value less than one. On the negative part the endpoint is extremal. Both \(u d/n\) and \(u'd/n\) lie below \(K\) for the next farther site \(j'\). Thus each surviving side contributes at most \(M G C_p/n\) to the increment, with \(G\ge n\max|\Delta b|\). A side that terminates contributes at most \(M e'(K-1)_+^{p-1}\) at its last site. With at most two sides and two terminal jumps in the complete row, \(\sum P_d=L/2\), and \(\max P_d\le .656 L^{2/3}\), the increase from the linear term *after taking the row mean* is at most
\[
 p M G C_p\,q/n+2p M e'(K-1)_+^{p-1}(.656)(q/n)^{2/3}.
\]

## An exact finite lookup for the regular and curvature terms

The finite table applies under \(q\le.16\) and \(.93\le v_i=b_i/a_i\le1.05\). The medium checker checks these scale conditions before using the lookup; it always retains the existing unconditional estimate as a second bound. At each of the 40 path orders, each row, and each distance, the lookup encloses the actual site scale with the natural profile certificate. It partitions \(d/n\) and the natural trial product \(a_i^{\rm trial}a_j^{\rm trial}\) into intervals of width \(1/64\), then rounds their scaled products outwards. The natural-to-trial factor 1.000001 is applied twice, as are the two perturbed scale factors. Since \(|k-d|/n\le\sqrt q\le.4\), it encloses the perturbed distance ratio in the corresponding interval enlarged by .4 at both ends and intersected with [0,1].

For fixed \(u\), the two entries \(x,z\) are separately affine in the two distance ratios. For fixed distances they are jointly affine in \(u\). By convexity, the maximum of \(H_p\) on these boxes is attained at corner proposals; additional outward rounding of \(x,z\) is handled by taking the four new endpoint combinations. The regular term is bounded at the same corners. The multiplier \(u^2\) of the curvature term is bounded by its site maximum. The script uses integer divided differences, including the exact diagonal formula.

For every \(p=3,\ldots,24\), the table returns (i) a common upper bound \(R_p\) for the regular row mean, including the diagonal entry, and (ii) \(D_p\), a common upper bound for the sum of the two curvature bounds at the same distance in the same row. Since the global squared displacement is \(L\), the curvature increase of a row mean is at most \(D_p q/n\). The conditional-moment diagram bound for the actual matrix can therefore insert the minimum of its previous direct entry bound and \(R_p\) plus the displayed linear correction plus \(D_pq/n\). It separately retains its chain and cycle bounds. This argument concerns actual signed entries; it does not assign these smaller moment bounds to the positive Fourier covariance majorant.

## Numerical closure

The finite true natural trace and scale bounds are checked at every size, with endpoint scale at most 1.088. The calibrated entrywise moments continue to justify the matrix statistic inputs for natural-entry-omitted-wick.js. The earlier two-sector estimates hold with directly checked Fourier bounds .20739,.10952,.09995 for the whole, odd and even sectors. For a nonidentity \(q\ge2/259^2>.000010\). The small comparison, including the bivariate Newton lemma, covers [.000010,.022] with worst slack .1332551. The medium comparison covers [.022,.145] and gives least adjusted lower 1.197630; the natural upper is 1.195864848. The mixed endpoint ladder covers [.145,.149], [.149,.175], [.175,.230], [.230,.310], [.310,.370], [.370,.410], [.410,.440], [.440,.460] and [.460,.470]. The universal scale inequality gives the uppermost range. The identity again gives equality directly.

Run `node cutoff-220.js natural-profile/profile.json` in the asymptotic directory. The numerical inequalities in this finite certificate are arithmetic consequences of the predecessor results cited in cutoff-260.md. In combination the unrestricted unresolved finite interval is 22–219. The order-21 disjoint certificate is recorded in ../../proofs/order-21.md.
