# The unrestricted distance-band minimum from order 3000

For every \(n\ge3000\) and every permutation \(f\) of the positive distance labels, write \(D_{ij}=|i-j|,\ A_{ij}=f(|i-j|)\) with \(f(0)=0\), and \(L=\sum(f(d)-d)^2\). Then
\[
        \log(\operatorname{per} A/\operatorname{per}D)\ge L/(256n^2).
\]
The new range is \(3000\le n\le10000\); cutoff-10000.md already covers the remaining larger orders. By capacity-displacement-024.md only \(0<L/n^2\le z=.24\) requires work. All references to the preceding fifth-minor expansion below use the definitions of cutoff-425000.md.

## Profile bounds for the interpolated matrix

Let \(h\) be the exact natural scales, \(H=\operatorname{diag}(h)\), and write \(a_i=nh_i\). The extrapolated piecewise linear profile \(g\) from natural-profile/large-displacement-3000.md approximates \(a_i\) to a multiplicative factor \(e^{.000016}\) for \(x_i=(i+1/2)/n\). The moment computation there gives \(n^{-1}\sum a_i^2<3.65\) (the upper bound is \((3.643854+.002448+116/(8n^2))e^{.000032}<3.65\)). The natural site differences satisfy \(n|\Delta a_i|<4.14\).

In a row of the interpolation \(A(t)\), the negative perturbation mass relative to \(HDH\) is at most half the sum of its absolute mass and its signed deficit. With \(z\ge L/n^2\), the absolute mass is at most \(a_i\sqrt{2(3.65)z/n}\) by Cauchy–Schwarz: the radial error at most doubles \(\sum\delta_d^2\). In capacity-displacement-024.md the two endpoint jumps are nonnegative, so the signed deficit is at most \(a_i(4.14)z/n\). Subtract these losses for rows \(i,j\) from their natural overlap.

The integer verifier natural-profile/interpolated-shape-3000.js uses 256 equal coarse cells. The minimum and maximum of the original step profile in each cell, decreased or increased by .00048 respectively, enclose \(g\). For two row cells and each integration cell it lower-bounds both kernels by the product of the two relevant minima and the minimum cell-to-cell distance. Lower-bound each such integral contribution to nine decimal places before taking minima and summing. The midpoint quadrature error for the continuous minimum is at most \((4(2.55)+2.55^2)/(4n)\) as in small-grid.md. Multiply by \(e^{-.000032}\), then subtract the two row-specific perturbation losses, using the cell upper bounds times \(e^{.000016}\) for \(a_i,a_j\). This proves that the raw overlap of \(HA(t)H\) is at least .3624. In the same cell pairs, use \(\min(1,|x_i-x_j|+\sqrt z)\) for the raw distance divided by \(n\). The largest entry of \(nHA(t)H\) is below 4.001. These are uniform constants for all \(t\), without any assumptions on the permutation beyond its squared displacement.

Applying the static scale enclosure of capacity-displacement-024.md with these raw bounds, let \(v_*=\sqrt{X_*/r_-}\) be the comparison upper bound \(u_i(t)/h_i\). The resulting explicit constants are \(m=2.592,\ l=1.058,\ e=1.114,\ s=4.102,\ \alpha=.350\) for the upper, lower and endpoint scales, largest stochastic entry and row overlap. Also
\[
 n\sum_i u_i(t)^2\le V=3.746,\qquad n\sum_k S_{ik}(t)^2\le \sigma=2.14.
\]
For the first, use \(3.65v_*^2\). For the second, a natural stochastic row has squared norm at most \(1.78/n\); the perturbation of the natural-scaled row has squared norm at most \(2m_0^4z/n^2\) with \(m_0=2.56\). Apply the triangle inequality, then multiply its squared norm by \(v_*^4\).

## Refined variation and omitted minors

Reflection symmetry makes the natural-distance part of the consecutive reciprocal-scale difference the signed sum of two opposite sides of the row. After cancelling reflected sites, its absolute value at every site is a sum over the central unmatched interval, with nonnegative terms. The contribution after converting to \(|\Delta u|\) involves three scale factors and is bounded by \(v_*^3\) times the *exact corresponding natural difference* \(|\Delta h|\). Thus in the pointwise spatial difference bound replace the earlier leading \(m^3\) by \(4.14v_*^3\). For the summed bound replace \(m^3/2\) by \(2(2.56-1.075)v_*^3\); the natural scales increase to the centre and then decrease. The existing perturbation terms and their denominators are unchanged. This gives \(D=12.72,\ D_1=3.66\) for \(n^2\max|\Delta u|\) and \(n\sum|\Delta u|\). Consequently use \(A_0=18.76,\ B_0=19.01\) in the adjacent-row bound \((A_0+B_0t\tau)/n\), with \(\tau=\sqrt{L/n}\).

Removing any \(r\) entries of one stochastic row removes at most \(d_r/n\), where
\[
 d_r=\min\{sr,\ v_*^2[1.78r+2.56^2\sqrt{2rz}]\}.
\]
The second bound follows by Cauchy–Schwarz on the \(r\) raw error entries. Use the exact per-depth recursion in cutoff-10000.md with \(sr\) replaced by \(d_r\) in its additive term and omitted fraction. Start at \(R=140\) with the old two-edge bound at the upper endpoint 10000. In the distinct-column expansion, the collision probability per pair is at most \(\sigma/n\) by Cauchy–Schwarz on the two stochastic rows. The new constants for \(n|M_r-1|\) are \(34,93,178,288,422\), and the centered single-index bounds at depths 2–5 are \(27.23,35.78,44.63,43.1\).

## Weighted outer difference

In the outer residual band, pointwise-in-\(i\) bounds on \(n^2|\Delta_j Z_{i,i+d}|\) can be multiplied by \(V\) instead of \(m^2\), because \(n\sum_i u_i u_{i+d+1}\le V\) for every band. Estimates known only after summing over the spatial site retain the pointwise factor \(m^2\). To specify precisely which bounds are used, let \(h=h_2,\ b_2=K_2+2s,\ F=\sqrt2m,\ \rho=\sqrt{z/3000}\) and let \(b(t)=D h +m P_2(t)\) be the weighted second-child envelope of cutoff-425000.md. The pointwise part (after averaging over bands with the nonnegative primitive weights) has envelope
\[
 m^2h+t[2b_2m^2\beta+2m^2h\beta]+F\rho t\,b(t),\qquad
 \beta=\sqrt{1.312}(z/3000)^{1/3}.
\]
The first term is natural-distance variation at each site. The next terms come from the \(d\)-dependent part of the removed midpoint and the two holes of offsets \(d,d+1\); prior to the band averaging their upper bounds depend on \(d\) but are uniform in \(i\). The last term is uniform at each spatial site by the ordinary interior shift estimate. The complementary spatial-average envelope is \(b_2(mD_1+m^2)/3000+D_1h/l+2m^2h\rho t\); the last term uses the nonrepeating column-boundary offsets as in the previous proof. Multiplying the first envelope by \(V\) and the second by \(m^2\) is valid independently for each band before taking the primitive-weighted sum. The exterior scale variation, the lost endpoint and the three explicitly restored bands retain their earlier bounds.

The ledger integrates these polynomials with exact arithmetic, including all omitted-minor recursions, and bounds the net normalized adverse contribution by **1.0598506**. The endpoint capacity gain is at least \(1.058^2\) in the same units, and \(1.058^2-1.0598506>1/256\). This proves the asserted permanent comparison.

Replay `node natural-profile/interpolated-shape-3000.js natural-profile/profile.json` and `node cutoff-3000.js` in this directory.
