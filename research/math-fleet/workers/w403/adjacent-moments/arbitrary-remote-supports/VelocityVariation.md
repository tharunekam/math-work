# Total variation of the factorial correction

Let \(k,j\) be the ordinary and exceptional moving cardinalities in an exact one-sided identity, and let \(h_w\) count exceptional marks with velocity \(w>0\). The notation and the common 2-adic Gauss valuation \(G\) are from [VelocityMultiplicity.md](VelocityMultiplicity.md). All actual exponents remain distinct positive integers on each side, and both fixed bases are arbitrary. Then
\[
 \boxed{\sum_w h_w^2\le(k+1)(4k+6j).}
\]
In particular if all exceptional marks have the same velocity, then \(j<(3+\sqrt{13})(k+1)\). With \(d\) different exceptional velocities, \(j\le10(k+1)d\) for all \(j,k\). More generally \(j\ge k+1\) implies \(j^2\le40(k+1)(\alpha^k-1)\), where \(\alpha=2(15/16)^{1/16}\). No formal rank, angular separation or upper exponent is assumed.

## Monotone perturbations of a minimum

On a side with \(n\) moving marks write \(A_q(t)\) for the sum of the \(q\) smallest real numbers among \(a_i+1-v_i t\) and \(A_0=0\). Each order statistic decreases with \(t\), since all underlying lines decrease. Therefore \(A_q-A_r\) decreases whenever \(q>r\). Put \(F=\min_q A_q\), and for \(d=1,3\) put \(\delta(q)=\operatorname{pc}(d-1)-\operatorname{pc}(d-1+q)\). The [exact irrational-minimum argument](VelocityMultiplicity.md) gives \(G=\min_q(A_q+\delta(q))\) everywhere.

We claim \(\operatorname{TV}(G-F)\le\sum_{i=1}^n|\delta(i)-\delta(i-1)|\), where TV denotes total variation on the real line. Add the changes in \(\delta\) one at a time, as steps of height \(s_i=\delta(i)-\delta(i-1)\) for all \(q\ge i\). For any prior offsets \(\beta(q)\), set
\[
 U(t)=\min_{q\ge i}(A_q(t)+\beta(q)),\qquad L(t)=\min_{q<i}(A_q(t)+\beta(q)).
\]
Then \(U-L\) decreases. Indeed for \(t_1<t_2\) take a minimizing upper index at \(t_1\) and a minimizing lower index at \(t_2\), and use the decreasing difference of those ordered indices. On adding the step, the change in the overall minimum is
\[
 \min(0,U-L+s_i)-\min(0,U-L).
\]
As a function of \(U-L\) this is monotone with range of width at most \(|s_i|\), for either sign of \(s_i\). Its variation over \(t\) is therefore at most \(|s_i|\). Subadditivity of total variation proves the claim.

The step is \(v_2(d-1+i)-1\). Its absolute values sum to the valuation of the rising factorial, plus the count of odd terms minus the count of even terms. For \(d=1\) this equals \(n-\operatorname{pc}(n)+(n\bmod2)\le n\). For \(d=3\) it is \(n+1-\operatorname{pc}(n+2)+(n\bmod2)\le n\); when \(n\) is odd, \(n+2\ge3\) is odd and has at least two binary ones. Since the two sides share \(G\), it follows that \(\operatorname{TV}(F_T-F_S)\le k+j\).

## Summing curvature across velocities

Take a closed interval containing all knots on both sides, then cut it at the ordinary knots into at most \(k+1\) affine pieces. Count each exceptional knot in exactly one piece, including any assigned endpoint. For a piece \(I=[L,U]\), let \(s_{I,w}\) count its exceptional knots of velocity \(w\). All exceptional hinges contribute nonnegatively to the difference between the value at the midpoint and the chord between the endpoints. A hinge with center \(x\in I\) contributes \(w\min(x-L,U-x)/2\). For one velocity class the numbers \(wx=b_i+1\) are distinct integers. The total from that class is therefore at least \(\frac12\lfloor(s_{I,w}-1)^2/4\rfloor\). This works with the same two endpoints and the same midpoint for every \(w\) on the piece.

The ordinary function is affine on \(I\), so twice the combined chord excess is at most the variation of \(F_T-F_S\) there. Summing, and using \(4\lfloor(s-1)^2/4\rfloor\ge s^2-2s\) for all integers \(s\ge0\), gives
\[
 \sum_{I,w}s_{I,w}^2\le4(k+j)+2j=4k+6j .
\]
Cauchy's inequality over the ordinary pieces gives the claimed bound on \(\sum_w h_w^2\). The common-velocity assertion follows by solving the resulting quadratic. For \(d\) different velocities, \(j^2\le d\sum h_w^2\), giving the asserted linear bound for \(j\ge k\); for \(j<k\) it already holds.

For the unrestricted estimate take \(j\ge k+1\), put \(H=5(k+1)\) and use the layers of distinct exceptional velocities defined in the earlier paper. The number of marks beyond the first \(H\) layers is \(\sum_w(h_w-H)_+\le\sum_wh_w^2/(4H)\le j/2\), using \((x-2H)^2\ge0\). If \(d_i\) are the sizes of the first \(H\) layers (padding by zeros), then \(\sum d_i^2\ge j^2/(4H)\). Their subset sums have cardinality at least \(1+\frac12\sum d_i^2\), and all these sums occur on the ordinary side. Applying its [equal-pair packing bound](VelocityMultiplicity.md) gives \(j^2\le40(k+1)(\alpha^k-1)\), as claimed.

Thus with a fixed number \(d\) of exceptional velocities the [full cardinality comparison](RecessionCardinality.md) bounds \(m<7(n+2)^{10d(k+1)/k}\), polynomial in \(n\) at fixed \(d\). With a common velocity the exponent is less than \((3+\sqrt{13})(k+1)/k\). All these statements concern moving families; numerical isolated candidates retain the earlier finite height bound at any cardinality pair excluded from such a family.

The verifier builds exact rational crossed-line breakpoints and checks the monotonicity of every step perturbation and the variation of the accumulated correction. It also checks the integer chord and finite layer inequalities. The adjacent-support statement is due to @kamijyojapan, with moment and finite triple predecessors by @RoaringRagnar, @YizhiJiao and @jknollm. [Source](verify-velocity-variation.cjs) · [Results](velocity-variation-check.json)
