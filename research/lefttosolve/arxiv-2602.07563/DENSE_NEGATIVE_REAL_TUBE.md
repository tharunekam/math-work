# A fixed-width complex neighborhood of the negative real diameter on 2k by 2k boards

For every k take m=n=2k and write u for the normalized physical spectral parameter. An absolute \(r>0\) exists such that the original transform has no zero for \(\operatorname{dist}(u,[-1,0])<r\). This result uses a positive exact interval expansion at negative real references. Combined with the positive real interval and first-pole results, it thickens the entire real diameter inside the original disk at this aspect ratio. It does not cover every nonreal point.

## Positive interval and horizon variables

Use the exact forward interval representation from the earlier interval-cluster proof (immutable source b72de1774a7283a02d337137754112b9121e8161). For clarity the entire representation follows here. Let \(s_l=2k-l,w_l=4k/(k+l),a_l=1-u w_l,K_l=1/a_l\), and \(K_{k+1}=1,w_{k+1}=0\). Given independent horizons \(T_l\sim\operatorname{Exp}(s_l)\), the full conditional transform is a product of the one-label transforms
\[
 X_i=K_i+(X_{i+1}-K_i)e^{-a_iT_i},\qquad X_{k+1}=1 .
\]
This is the independent-death physical queue, by the rate-one lifetime integral at each stage. Telescoping gives
\[
 X_i/K_i=1+\sum_{j=i+1}^{k+1} z_{ij}\exp[-\textstyle\sum_{l=i}^{j-1}a_lT_l],
 \qquad z_{ij}=(K_j-K_{j-1})/K_i.
\]
At real \(u_0<0\) all these activities are positive. Birthplace i chooses the empty interval of weight 1 or one of the intervals \([i,j)\) of weight \(z_{ij}\). Horizon spin \(x_l\ge0\) has measure \(q_l e^{-q_l x_l}dx_l\), \(q_l=s_l/a_l\). Its pair log weight with birthplace i is \(-x_l\mathbf1_{l\in I_i}\), independent of u. This gives the physical transform divided by \(\prod K_i\), by the real change of variables \(x_l=a_l T_l\). The integral is analytic near any fixed negative real reference because \(\Re q_l>0\) there, and it represents the same physical rational function by analytic continuation.

Fix \(u_0\in[-1,0)\), and write q for the reference rates where unadorned. For complex \(|u-u_0|\le\delta\), the relative log activity of each nonempty interval is \(O_{u_0}(\delta)\), uniformly in i,j,k. Indeed the differences of adjacent K's factor as u times the difference of the w's divided by the adjacent denominators, including \(w_{k+1}=0\). The empty state has zero relative log. Each complex rate satisfies \(|q_l(u)-q_l|\le C\delta q_l\), with the same type of bound for its relative log. We will absorb this small disturbance via the two kinds of spin.

## Precise complex response estimates

For a discrete real probability P and a relative complex log likelihood H of oscillation at most \(\eta\), the complex probability \(P_c=e^H P/P(e^H)\) exists, has total variation at most 2, and
\[
 |(P_c-P) f|\le(1+O(\eta))\frac{\eta}{4}\operatorname{osc}f
 \tag{1}
\]
for real f. Subtract one value of H. The denominator has modulus at least \(2-e^\eta\), and the diameter of \(e^H\) is at most \(e^\eta\eta\). Projecting into the real direction of the covariance and applying the variance bound for bounded real observables proves (1).

Suppose instead P is a mixture of exponential laws with rates at least \(q>0\). Then \(\operatorname{Var} X\le q^{-2}\). In fact, if m is the mixture mean, \(\mathbb E X^2=2\mathbb E R^{-2}\le2m/q\) and \(2m/q-m^2\le q^{-2}\). Suppose H is complex Lipschitz of constant \(p\le\epsilon q\), normalized at zero. The normalized complex probability exists, has bounded total variation, and
\[
                   |(P_c-P)X|\le (1+O(\epsilon))\,p/q^2 .
 \tag{2}
\]
Indeed P is stochastically dominated by \(\operatorname{Exp}(q)\), so \(P|e^H-1|=O(p/q)\). The independent-copy covariance identity gives \(|\operatorname{Cov}(X,H)|\le p\operatorname{Var}X\). The covariance with the remainder \(e^H-1-H\) is at most
\(\tfrac12p^2\mathbb E[(X+1/q)X^2e^{pX}]=O(p^2/q^3)\), with uniform constants for \(p/q\le1/4\). Division by \(P(e^H)\) proves (2). An additive constant in H is immaterial in both comparisons.

## Recursive comparison with arbitrary boundary fields

For every subset of active sites of both kinds, allow a frozen label to contribute a real probability mixture of its interval fields, and a frozen horizon to contribute an arbitrary finite nonnegative value to its pair fields (equivalently the mean of a mixture with that finite mean). Ignore interactions among frozen sites. Compare complex parameters and the real reference with these same boundary data. An active horizon marginal at the reference is always a mixture of exponential laws of rates at least \(q_l\): condition on the active interval choices, where the rate is \(q_l\) plus their occupation and the nonnegative exterior occupation. This remains true after integrating all other active horizons.

We induct on the number of active sites. The claims are nonvanishing, relative one-label log likelihood of oscillation at most \(\eta\), and relative one-horizon log likelihood Lipschitz with constant at most \(p_l\). The choices of the small numbers follow below. Given one spin, its relative unnormalized log marginal is its relative site log weight plus the difference of complex and real log partitions on one fewer site with that spin frozen. Logs of the latter exist by induction with branches continued from the real reference. Pair fields have no direct complex perturbation, even if a frozen horizon value is arbitrarily large.

When two choices of the fixed birthplace i are compared, interpolate their exterior fields in the smaller system with their probability mixture. Differentiating the smaller relative log along the interpolation gives a sum of differences of complex and reference mean horizons, with coefficients of modulus at most one, supported at \(l\ge i\). Equation (2) at the smaller size therefore bounds the new label oscillation by
\[
                         C_{u_0}\delta+(1+O(\epsilon))\sum_{l\ge i}p_l/q_l^2.
 \tag{3}
\]
Here \(\epsilon=\max_l p_l/q_l\). On fixing a horizon l at value x, differentiation of its smaller relative log with respect to x yields differences of expected occupation indicators for the labels \(i\le l\). Equation (1), plus the slope of the relative one-site log density, bounds its new Lipschitz constant by
\[
                        C\delta q_l+(1+O(\eta))l\eta/4 .
 \tag{4}
\]
Analytic differentiation and the real boundary interpolation are justified either by the finite sum over all intervals or by exponential domination; the exponentials in each active horizon retain positive real rates. These differences are with lower-system marginals only. Once (3) or (4) is within budget, integrating over the new spin cannot give zero, by the respective normalized-exponential bound in (1) or (2). This starts with the empty system of partition one and completes the induction whenever both budgets hold.

## A strict feedback margin at the worst endpoint

For all \(-1\le u_0<0\), the worst values of \(q_l^{-1}\) occur at −1. There \(q_l^{-1}=[(x+5)/((1+x)(2-x))]/k\), \(x=l/k\). Consequently
\[
 \limsup_{k\to\infty}\sup_{-1\le u_0<0}\sum_{l=1}^k \frac{l}{q_l^2}
 \le \int_0^1 \frac{x(x+5)^2}{(1+x)^2(2-x)^2}\,dx
 =\frac{41}{9}-\frac{43}{27}\log 2 < \frac72 .
\]
The exact integral follows by partial fractions, with coefficients \(-8/27,-16/9,35/27,98/9\) against \((x+1)^{-1},(x+1)^{-2},(x-2)^{-1},(x-2)^{-2}\) respectively. The final strict inequality uses \(\log2>2/3\), also immediate from the midpoint integral lower bound. For all large k the sum is thus at most 3.6; also \(\sum q_l^{-1}\) and \(\max l/q_l\) are bounded by absolute constants.

For explicit slack take \(p_l=2C\delta q_l+1.02\,l\eta/4\), increasing C to cover (4). Choose \(\eta\) small first and then \(\delta\ll_{u_0}\eta\), so both error multipliers in (3) and (4) are below 1.01 and \(\epsilon\) is small. Equation (4) is within budget; (3) is at most \(O_{u_0}(\delta)+1.01\cdot1.02\cdot3.6\eta/4<\eta\) after reducing \(\delta\) again. This proves a fixed complex neighborhood of each negative reference, uniformly for all large k. Each of the finitely many remaining ranks has a positive physical value and is analytic there. On a compact negative subinterval a finite subcover now works for all k. The positive rank-uniform origin disk on these boards (for example \(e^{-7/2}/30\) from the cited cluster argument) supplies the missing open neighborhood of zero. Compactness of \([-1,0]\) gives a positive common width.
