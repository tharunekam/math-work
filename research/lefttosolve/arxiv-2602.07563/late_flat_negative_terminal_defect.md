# Absolute terminal-defect insertion at a negative tilt loses an exponential after exact gap integration

Take a flat queue with fixed positive terminal gap \(g\), including \(g=1\). Fix \(0<A\le 1/8\) and let \(a=-A+it\) for a sufficiently small, fixed nonzero real \(t\). Let \(\alpha=1-a\), \(b_0=1+A\). Write \(\nu_l=k+g-l\), and let \(E_l\) be independent exponentials of these rates, \(1\le l\le k\). Each tag born at stage \(i\) has available time \(T_i=\sum_{l=i}^k E_l\). The constant-price terminal tag factor is \(\alpha^{-1}(1-a e^{-\alpha T_i})\). Expanding around the uncensored value \(\alpha^{-k}\) and integrating every gap exactly gives
\[
 R_k(a)=\alpha^k F_{\rm flat}(a)=
 \sum_{S\subseteq[k]} (-a)^{|S|} \prod_{l=1}^k
        \frac{\nu_l}{\nu_l+\alpha c_l(S)},
 \qquad c_l(S)=|S\cap[1,l]|.
\]
The ratio of the sum of the absolute values of these exact integrated terms to the modulus of \(R_k(a)\) grows at least \(\exp(c_{A,t}k)\) for sufficiently large \(k\). This occurs even in an arbitrarily narrow fixed complex disk about the real negative tilt. Thus an absolute sum over newly inserted terminal endpoints in the saturated deletion representation cannot supply a relative bounded-gap comparison. It still loses the cancellation after integrating all independent preceding gaps, even when their prices are constant.

Indeed with \(r=|S|\) the complex denominator modulus is bounded below relative to its real-center reciprocal product by
\[
 \exp\left[-\tfrac12 t^2\sum_l\left(\frac{c_l(S)}{\nu_l+b_0c_l(S)}\right)^2\right]
 \ge \exp[-t^2 r/(2b_0)].
\]
For the last inequality use \(c_l\le r\) and, for \(r>0\), bound the sum by \(\sum_{j=1}^\infty (r/(j+b_0r))^2\le\int_0^\infty(r/(x+b_0r))^2dx=r/b_0\). The case \(r=0\) is immediate. Therefore the absolute sum dominates
\[
               \mathbb E\prod_i(1+w e^{-b_0T_i}),
 \qquad w=|a|e^{-t^2/(2b_0)}.
\]
Since \(\log(w/A)=\tfrac12\log(1+t^2/A^2)-t^2/(2b_0)>0\) for small nonzero \(t\), this is the physical real-price flat marked polynomial, divided by \(b_0^{-k}\), at positive terminal mark \(y=(w-A)/b_0\). The negative-center terminal-mark integral gives a direct exponential lower bound: its powered factor is \(1-p^{b_0}+(b_0/A)y(p-p^{b_0})\), which exceeds \(1+\epsilon\) throughout a small fixed interval of positive \(p\) for every \(y>0\). All other real factors are positive and the beta normalization is at least one. In contrast the exact flat product is
\[
                 R_k(a)=\prod_{l=1}^k\frac{g+l}{g/\alpha+l}.
\]
Its log modulus is \(O_{a,g}(1+\log k)\), by summing its factors' \(O_{a,g}(1/l)\) logs. This establishes the exponential disparity.

## Exact extent of the available saturated deletion bounds

In the variable-price saturated system write \(\alpha_l=1-u n/(n-k+l)\). The proof in `SATURATED_NEGATIVE_REAL_TUBE.md` still gives all its nonvanishing and background-deletion conclusions when the first \(k-1\) horizon rates are changed from \(k-l\) to \(k+g-l\), but the final stage is allowed to run to extinction. Indeed \(q_l^0=(k+g-l)/\alpha_l^0\) is increased. All the lower bounds on \(q_l^0\), upper bounds on \(1/q_l^0\), quantile attenuation estimates, and the insertion smallness \(l(1-b_l)/q_l^0\le A\) retain their favorable directions; the relative complex perturbation of \(q_l\) is unchanged. The endpoint masses \(b_i,b_j-b_{j-1}\) up to stage \(k\) are identical. Only the finite terminal censor remains. Its added endpoint has bare relative mass \(-u\) for every label, with interval reaching the last horizon. Merely allowing arbitrary nonnegative stage backgrounds in the saturated theorem does not control a sum of these extensive endpoint choices; the all-flat proof above quantifies the cancellation encountered by that attempted use.
