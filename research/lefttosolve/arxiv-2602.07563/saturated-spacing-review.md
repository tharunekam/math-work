# Independent review and square endpoint for the saturated spacing law

Reviewed **saturated-spacing-residual.md** at SHA-256 **3ef9341ed053d730dad94b845785f21c1e4d8da853e9a8b42353e080748a1d22**. Its positive threshold construction proves the stated law for $1\le i<m$. An independent queue derivation from the [decreasing reward profile](square-shape-residual.md) proves the same residual law including $i=m$ with the first height fixed at zero. The initial zero-rate tilt from the word proof is unnecessary for the endpoint derivation.

## Review of the edge-word route

The nonnegative Taylor expansion of $\exp(W/m)$ can be integrated after breaking the $h$ time coordinates of each term into their strict orderings (tie sets have zero measure). Summation over all ordered edge choices makes these $h!$ orderings equal; this exactly removes the factorial. An endpoint appearing first as a head imposes both its $U$ threshold and its $V$ threshold. All used labels impose the $U$ threshold once, and all used heads impose the $V$ threshold once, even with loops or repeated edges. For a given prefix of $h$ edges ordered by decreasing times the total independent exponential hazard is $(1-u)\ell+ud$. Integrating each ordered time gap gives the word weights in the finite normalized queue identity. At $0<u<1$, Tonelli is valid and the earlier positive bound is finite at $i<m$.

The minimum of clocks of rates $1-u$ and $u$ is unit exponential. Its winning clock is independent of the minimum, and the first clock has an independent rate-$(1-u)$ overshoot precisely when the second wins. Conditional on the ordered minima, the row integrals in $W$ depend on disjoint overshoot variables. The term with zero overshoots is the sum of their pairwise minima divided by $m$, which on a spacing with $s$ surviving labels contributes $s^2/m$ times its length. Tilting an independent rate-$s$ spacing accordingly changes its rate to $s(1-s/m)$ and its total mass by $(1-s/m)^{-1}$. All these rates are positive for $i<m$. Direct integration by parts in the remaining overshoot yields the supplied tail $q_r(t)=(s_r(t)/m)\exp[-t+\int_0^t s_r(v)/m\,dv]$. It is nonnegative and right-continuous, nonincreasing between jumps and decreasing at jumps, and becomes zero beyond the final height. This supplies a valid conditional lifetime including the possible atom at zero. Cancellation of the baseline normalizer gives the transform identity on $0<u<1$. Both laws have transforms finite on a real neighborhood of zero; uniqueness identifies the distributions. The Bernoulli indicator probabilities are deterministic given the heights, hence are independent of each other and the entire height vector. Conditional times can still share the heights.

## A direct proof for every $1\le i\le m$

Transpose the original $m$-by-$i$ full column matching to the $i$-by-$m$ matrix and use the queue with $i$ births, its *row dimension* equal to $i$ and its final horizon infinite. This uses the previously checked square-corner version of Theorem 8. The dimensionless cost is $mC$. At stage $j$, its reward per live particle is
$$
 h_j=\frac m{m-i+j}=\frac1{1-s/m},\qquad s=i-j.
$$
It is nonincreasing and $h_i=1$. The original finite horizon from the $j$th birth to the $(j+1)$st is an independent $L_j\sim\operatorname{Exp}(s)$ for $1\le j<i$. Change to the common time coordinate that runs $h_j$ times as fast during this interval. Set $H_1=0$ and
$$
 H_{j+1}-H_j=h_j L_j\sim\operatorname{Exp}\big(s(1-s/m)\big),\qquad j<i.
$$
These $i-1$ spacings remain independent. No expression here uses the index $s=i$, and all included rates are positive even at $i=m$. The first spacing in the word construction for $i<m$ shifts every $H_j$ equally. Conditional survival uses only height differences, so the two height conventions give the same law.

In this common coordinate the particle's conditional residual tail from the general profile proof is $(1-1/h_j)e^{-t_{\rm old}}$. During stage $j$ its first factor equals $s/m$. Starting at the $r$th birth, the accumulated old time when new time equals $t$ is $t-\int_0^t s_r(v)/m\,dv$. Substitution gives exactly the word proof's conditional survival function. Given these spacings construct the times independently and choose an independent $G\sim\operatorname{Gamma}(i,\mathrm{rate}\ 1)$. The profile decomposition now gives $mC\stackrel{\rm law}=G+\sum_r T_r$. This includes $i=m=1$ with no spacings and no residual. The independent sum of original column minima furnishes the same gamma factor, so cancelling that factor in the Laplace transforms identifies the residual law for actual square matchings as well. No divergent word tilt or zero-rate spacing is required.

This independent derivation confirms the spacing identity through the square boundary. The distributional identity alone leaves nonvanishing of the residual transform in the whole unit disk unresolved.
