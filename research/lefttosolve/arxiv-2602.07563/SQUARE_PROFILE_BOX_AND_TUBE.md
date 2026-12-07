# The saturated-square Poisson profile on a closed box and a widening tube

Write \(t=k^2(1-u)\) on the saturated square \(k=m=n\). This note concerns the limiting function
\[
 S(t)=\lim_{k\to\infty}S_k(t)=\mathbb E e^{B(t)},\qquad
 B(t)=\int_0^\infty\exp\!\left[-\frac1t\int_0^q(1+N(v))\,dv\right]dq
\]
of SQUARE_SPACINGS_POISSON_PROFILE.md, Git blob dc25b4e8328ba758721cfd0e48b9b842b1be034f. Here \(N\) is the unit Poisson process. The following results use the physical first-pole normalization.

* \(S\) has no zero on \(0\le\Re t\le20,\ |\Im t|\le20\). The finite square natural numerator is zero-free on this entire scaled closed box for all sufficiently large ranks.
* For some absolute \(c>0\) and all sufficiently large real \(x\), \(S(x+iy)\ne0\) whenever \(|y|\le c(x/\log(2+x))^{1/4}\). Every fixed compact subset of this limiting nonzero region transfers to sufficiently large finite ranks.
* The estimate \(c_1\sqrt{x}\le\log S(x)\le C_1\sqrt{x\log(2+x)}\) holds for all sufficiently large positive real \(x\).

These results leave the rest of the right half-plane open. A right-half-plane zero of \(S\) would transfer to the conjectured physical disk.

## Independent review and continuation to the boundary

For the spacing law in dc25b4e8, multiplying an independent \(\mathrm{Exp}(k-i)\) horizon in stage \(i\) by \(k/i\) gives the stated hazard \(i(k-i)/k\). The square-shape residual survival at chronological age \(r\) is \((1-1/h_i)e^{-r}\), with \(h_i=k/i\). Changing to the displayed height coordinate gives the conditional survival in that manuscript, including the atoms when a stage ends. The independent gamma factor is furnished by the prior square-shape residual identity. Conditional on an initially susceptible tagged target, the additional auxiliary vertex cannot affect original infections before either distinguished infection occurs. The uniform stopping rank and exponential spacings in the \(k+1\)-vertex epidemic follow from independent exponential edge clocks.

Let \(p_{s,d}=[v^d]\mathbb E e^{vB_s(t)}\), where \(B_s\) has \(s+N\) in the integrand. Conditioning on an initial time interval \(h\) gives \(s v\,\partial_v P_s=t[(v-1)P_s+P_{s+1}]\): the integrated initial reward contributes \(hv\), the future discount contributes \(-hsv/t\) in its argument, and the single Poisson jump contributes \(h(P_{s+1}-P_s)\). The \(O(h^2)\) expectations are uniform on compact subsets of the right half-plane and bounded mark sets, since \(|B_s|\le1/[s\Re(1/t)]\). Thus
\[
 p_{s,0}=1,\qquad p_{s,d}=\frac{t}{sd+t}(p_{s+1,d}+p_{s,d-1}),\qquad
 S=\sum_{d\ge0}p_{1,d}. \tag{1}
\]
The finite physical recurrence in dc25b4e8 has both numerator multipliers bounded by \(|t|\), and its denominator is \(sd\,k/(k-s)+(1-d/(k-s))t\). In any bounded set \(\Re t\ge-1/2,\ |t|\le K\), the modulus of that denominator is at least \(sd-1/2\ge sd/2\). Thus the common factorial bounds and uniqueness argument in the original proof work with \(2K\) in place of its compact bound. This continues the profile and the locally uniform convergence across the whole imaginary axis, using the identity theorem on connected neighborhoods. In the open right half-plane, the original nonincreasing-density sine-integral argument also checks; it puts all sample phases in a common interval of width strictly below \(\pi\) in its stated strip.

## An integer argument-principle certificate

Use check_square_profile_box.py, blob 9600f9787bb44635a572561ff9541891f6d45045. It takes only Python's integer arithmetic and integer square root. For the upper-quadrant square \(0\le\Re t,\Im t\le20\), take \(K=29\ge|t|\). For clarity, the following uniform errors justify the finite recurrence evaluated by the checker.

In the closed right half-plane \(|t/(sd+t)|\le K/(sd)\). An inductive majorant for (1) is
\[
 |p_{s,d}|\le M_s(2K/s)^d/d!,\qquad M_s=\prod_{h\ge s}\max(1,2K/h).
\]
The normalized two contributions from \(p_{s,d-1}\) and \(p_{s+1,d}\) each cost at most \(1/2\). One may first prove this for finite rectangular truncations and then pass to the unique bounded solution, or repeat the same inequality for the actual finite-square majorant and take the limit. The latter uses the stronger right-half-plane finite bound \(K/(sd)\). Setting every degree above \(D\) to zero has no influence on smaller degrees and loses at most \(2(2K)^{2K+D+1}/[(2K)!(D+1)!]\) at the endpoint when \(D\ge4K\).

Set the boundary \(p_{L+1,d}\) to zero for \(d\ge1\) in a second truncation and retain \(p_{s,0}=1\). For the differences in one row, iterate the \(d-1\) term. The coefficient sum of an incoming unit error at degree \(j\ge1\) is at most \((K/s)\exp(K/s)\), since each successive vertical multiplier is at most \(K/(sd)\). Hence the endpoint degree-sum error is bounded by
\[
 \|p_{L+1,\ge1}\|_1\,K^L e^{K\sum_{s=1}^L1/s}/L!
 \le 3K^L(3L)^K/L!\qquad(L\ge2K).
\]
The checker selects \(L=232,D=249\); each truncation error is at most one tick of size \(2^{-90}\). No extrapolation from numerical approximations is involved.

For a dyadic contour segment with midpoint \(z\) and half-length \(r\), a disk encloses every value of \(f_v(t)=t/(t+v)\), \(v=sd\). Its midpoint is the rational \(f_v(z)\) rounded down to the tick grid on both coordinates, costing two ticks. Its additional radius uses
\[
 |f_v(t)-f_v(z)|\le rv/(|v+z|\cdot\inf_{\rm segment}|v+t|).
\]
A lower bound for each denominator comes from integer square roots; coordinate minima in the first quadrant bound the second one. Propagating disks with upper integer square roots and outward-rounded radii bounds the triangular product and the endpoint sum. Adaptive bisection retains a segment only when its entire image lies strictly in one of the four open coordinate half-planes. Consecutive chosen half-planes share the true image at their common endpoint. Thus their arguments can be lifted through quarter-turns; two consecutive directions cannot be opposite. The sum of signed quarter-turns divided by four is the winding of the true image. This follows also by joining the chosen half-plane centers in argument space across their overlapping open intervals.

On running the checker with side 20, its 462 certified segments have counts \(4,7,7,7,23,50,66,174,124\) at depths 2 through 10, respectively. The exact signed quarter-turn sum is zero. Formula (1) is holomorphic on a neighborhood of the contour and its interior, and the enclosure excludes all boundary zeros. The argument principle gives zero interior zeros. Real symmetry supplies the lower half. Uniform convergence on the closed box, compactness and the finite nonvanishing natural denominator after removing the \(t=0\) pole prove the stated finite-square consequence. At \(t=0\) the normalized transform equals one.

## An unbounded widening region

Let \(E_j\) be the independent chronological waiting times of the unit Poisson process. Set \(A_j=\sum_{i=1}^j i E_i\) and \(h_j=1/[j(j+1)]\). Integration over each interarrival interval and summation by parts give the exact absolutely convergent path identity on \(\Re t>0\)
\[
 B(t)=t\sum_{j\ge1}h_j(1-e^{-A_j/t}).
\]
In particular \(B(x)\) is real and belongs to \([0,x]\) when \(x>0\). On \(|t-x|\le x/2\), there is an absolute bound
\[
 |B'(t)|\le C B(x)/x. \tag{2}
\]
In fact \(\Re(1/t)\ge c/x\), \(|1/t|\le 2/x\); for \(h=A_j/x\) the derivative of the \(j\)-th unweighted term has modulus \(|1-(1+A_j/t)e^{-A_j/t}|\le C\min(h,1)\le C'(1-e^{-h})\), using Taylor's bound for \(h\le1\) and exponential decay thereafter. Summation proves (2).

Write \(L_x=\sqrt{x\log(2+x)}\), \(s=\lceil\sqrt{x/\log(2+x)}\rceil\), and \(T_s=\sum_{j\le s}E_j\). On every path the initial hazard slope is at least one, and after \(T_s\) it is at least \(s+1\). Therefore
\[
 B(x)\le x[1-(1-1/(s+1))e^{-T_s/x}].
\]
If \(B(x)\ge v\) with \(0\le v<x\), then \(T_s\ge v+v^2/(2x)-x/s\), using \(-\log(1-v/x)\ge v/x+v^2/(2x^2)\). The gamma Chernoff estimate at parameter \(1-1/x\) now gives, for \(x\ge2\),
\[
 \Pr(B(x)\ge v)\le \exp[-v-v^2/(2x)+C L_x], \tag{3}
\]
since \(T_s\) has moment \(x^s\) at that parameter, \(v+v^2/(2x)\le3x/2\), and \(x/s+s\log x=O(L_x)\). This also holds where its upper bound exceeds one.

Take \(b=A\sqrt{xL_x}\), with a fixed sufficiently large \(A\). For \(b\le v\le x\), (3) is at most \(\exp[-v-v^2/(4x)]\). Consequently for \(0\le\lambda\le b/(8x)\),
\[
 \mathbb E[e^{(1+\lambda)B(x)};\ B(x)>b]
       \le [1+(1+\lambda)x]e^{-b^2/(8x)}=o(1). \tag{4}
\]
This follows by integrating the tail beyond \(b\), including the endpoint contribution. On \(|y|\le c x/b\), put \(\lambda=C|y|/x\), using (2). For large \(x\), this lies in the range of (4). On \(B(x)\le b\) equation (2) gives \(|e^{B(x+iy)}-e^{B(x)}|\le(e^{Cc}-1)e^{B(x)}\). On the complement its integrated modulus is \(o(1)\) by (4). Choose \(c\) so that \(e^{Cc}-1<1/4\); since \(S(x)\ge1\), the relative difference \(|S(x+iy)-S(x)|/S(x)\) is below \(1/2\) for all sufficiently large \(x\). This proves the widening tube.

Finally (3) implies \(S(x)\le1+e^{CL_x}\int_0^x e^{-v^2/(2x)}dv\). For the lower bound Jensen gives \(\log S(x)\ge\mathbb E B(x)\ge\int_0^{\sqrt{x}}\exp[-(q+q^2/2)/x]dq\), because \(\mathbb E\int_0^q(1+N(v))dv=q+q^2/2\). This proves the two real-ray growth bounds without a hypothesis on the zeros.
