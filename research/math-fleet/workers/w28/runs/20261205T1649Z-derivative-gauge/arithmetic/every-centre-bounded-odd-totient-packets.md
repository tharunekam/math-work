# Separated anchors with uniformly bounded odd totient Euler factor at any centre

Fix $0<x<1$. There is a nested sequence of actual squarefree anchors $B_i$ with $R_{B_i}>x$, $t_i=1/(R_{B_i}-x)\to\infty$, $P^+(B_i)\le t_i^{0.9}$ eventually, $\log B_i/\log t_i\to5$, and $\sup_i\sigma_{-1}(\operatorname{odd}\phi(B_i))<\infty$. Each step can be taken with
$$
  t_i^{4/5}<p_{i+1}-Q_{B_i}\le2t_i^{4/5},\qquad
  Q_B=R_B/(R_B-x)=1+xt_i .
$$
The union of the new odd prime divisors of $p_i-1$ has finite reciprocal sum. This gives the bounded-height separated inputs for the short-offset packet estimates at every real centre.

Start by considering primes in increasing order and taking one exactly when the new ratio remains strictly above $x$. The positive ratios decrease to $x$: if their limit exceeded $x$, all sufficiently large primes would be accepted and their Euler product would vanish. Infinitely many primes are also rejected, since eventual acceptance of all primes is impossible. Just after a sufficiently late rejected prime $r$ the current label has $P^+(B)<r\le Q_B$, and $t$ is as large as desired.

At the next step write $W=t^{4/5}$ and use primes in $Q+W<p\le Q+2W$. The abundance and arithmetic constraints needed here follow from the short-interval Siegel–Walfisz theorem of A. Kanigowski, M. Lemańczyk and M. Radziwiłł, *Prime number theorem for analytic skew products*, Proposition 9.4. For fixed $A>0$, width $W>N^{7/12+\varepsilon}$ and reduced $a\bmod d$ with $d\le(\log N)^A$, it gives the $\log p$-weighted sum $W/\phi(d)$ with relative error $O_{A,\varepsilon}((\log N)^{-A})$. Here $N=Q+W\asymp_x t$. Conversion to counts for all seen progressions costs relative $O_x(W/(t\log t))$ using $\log p=\log N+O(W/N)$.

Put $M_i=(i+i_0)^2$, $i_0\ge3$ fixed. At stage $i$ exclude all primes $p=1\bmod\ell$ with $3\le\ell\le M_i$. There are $\gg_x W/(\log t\log M_i)$ survivors. To justify the uniformity inductively, every possible preceding step has exact $t'=tp/(p-Q)$, hence $\log t'=(6/5)\log t+O_x(1)$. Starting sufficiently late gives $\log t_i\gg_x (6/5)^i\log t_0$ for all $i$. For logarithmic prime weights use odd-order Bonferroni truncation of inclusion-exclusion through an odd $k$ exceeding $20\sum_{3\le\ell\le M_i}1/(\ell-1)+C$. Each modulus is $\le M_i^{k+1}\le\log t_i$ for all $i$ after enlarging the starting size: its logarithm is $O(\log(i+i_0)\log\log(i+i_0))=o(i)$. In the independent residue model the truncation error from the product is bounded by $(\sum1/(\ell-1))^{k+1}/(k+1)!\ll(\log M_i)^{-3}$. The main product $\prod(1-1/(\ell-1))\asymp1/\log M_i$ follows from Mertens. The sum of the absolute reciprocal-totient coefficients in the expansion is at most $\prod(1+1/(\ell-1))\ll\log M_i$, so the errors of Proposition 9.4 with $A=3$ are negligible uniformly. Increasing the absolute $C$ handles the bounded initial $M_i$.

For $b_M(p)=\sum_{\ell\mid p-1,\ \ell>M}1/\ell$, Brun–Titchmarsh on this interval gives
$$
 \sum_{\substack{Q+W<p\le Q+2W\\p\ {\rm prime}}} b_M(p)
 \ll_x {W\over\log t}\left({1\over M\log M}+{1\over\sqrt W}\right)
$$
when $M=M_i$. Indeed for $\ell\le\sqrt W$ the prime count in $1\bmod\ell$ is $O(W/((\ell-1)\log W))$. For $\ell>\sqrt W$ every $p-1\asymp t$ has boundedly many such factors; count all interval primes by Brun–Titchmarsh at modulus one. Since $M_i$ is negligible compared with $W$, even after restriction to the survivors some prime has $b_{M_i}(p)\ll_x1/M_i$. The new $p$ is larger than the old largest prime, and $p<Q'=1+xt'$ at all sufficiently large steps, giving induction. Summing $1/M_i$ shows that the odd prime union has finite reciprocal sum and thus bounded Euler product, including any multiplicities in the totient. The seed contributes a fixed finite factor.

Finally $\log p_{i+1}=\log t_i+O_x(1)$. Solving the two recurrences, or summing their geometric progression backwards, gives $\log B_i/\log t_i\to1/(6/5-1)=5$ and $\log P^+(B_i)/\log t_i\to5/6$. These anchors alone have finite total $V_j$. Their role is an existence input at the prescribed centre.

## The genuine deep packet at such anchors

More generally fix $D>0$, a height bound $H_0$, a separation $\epsilon_0>0$ and an odd divisor-sum bound $K_0$. There are constants $c>0,C<\infty$ and a fixed packet with the following uniform property. Every sufficiently late true anchor $B$ with $h_B\le H_0$, $P^+(B)\le t^{1-\epsilon_0}$ and $\sigma_{-1}(\operatorname{odd}\phi(B))\le K_0$ generates genuine terminal labels $m$ with largest prime $p$ such that
$$
 0<p-Q_{m/p}\le p^{-D},\qquad
 \sigma_{-1}(\operatorname{odd}\phi(m))\le C,\qquad
 \sum_m V_0(m)\ge c V_0(B).
 \tag{1}
$$
One may replace $V_0(m)$ by the registered $U_m=V_1(m)+V_0(m)/4$. A corresponding selection by the *parent's* odd Euler factor retains a strictly negative contribution to registered $D_{\rm actual}-2.1J_{\rm continuous}$. The selection in the continuous integral only uses integer primes below its real final candidate.

We use the separated-anchor part of our earlier unpublished W28 note [bounded-height-multiscale-signed-transfer.md](bounded-height-multiscale-signed-transfer.md), Git blob 9334e521a1150e178db1eb48bea6b26d1cd1a452, especially (1), (2) and “Summing all scales”. Its prime exponential sum input is the companion [polynomial-witness-free-prime-blocks.md](polynomial-witness-free-prime-blocks.md). The extension proved here controls the shifted prime divisors of the correcting primes, including the fine coordinates. We spell out the needed modifications.

Use no optional slots. In that construction $Z=(3/4)/\log(R_B/x)\asymp_x t$; the first prime $q_0\in[Z,2Z]$, and $s-1$ further mandatory prime coordinates $q_i$ occupy disjoint narrow positive-width exponent ranges just above $1$. Two separated top primes $r,p$ occupy fixed exponent intervals $\mathcal A,(\beta_0,\beta_1)$. Take the time window $t^{\lambda_0}<T_m<t^{\lambda_1}$ with $\lambda_0>\max(3,D+2)\beta_1$. The upper polynomial cutoff of the old theorem can be taken as large as required. Choose $s$ after these parameters, one larger than needed for the frequency estimates, and $s>\lambda_1+2$. Thus $p-Q_{m/p}=pT_{m/p}/T_m\ll p^2/T_m\le p^{-D}$ for sufficiently large $t$, for actual or real $p$. Every earlier eligibility/short-cutoff condition in the cited construction is preserved. Its local limit and integration yield total packet weights $V_0(B)(I_j(h_B)+o(1))$ for both true and continuous versions, with $I_0$ a positive constant and $I_1$ bounded uniformly for $h_B\le H_0$.

For each fixed $M$ and each integer prime slot $q$ define $b_M(q)$ as above. In either packet we claim the upper estimate
$$
 \sum_{\rm packet} {V_j(m)\over V_0(B)}
       \sum_{q\ {\rm added\ prime\ slots}} b_M(q)
 \ \ll_{\rm packet,j}\ {1\over M\log M}+o_M(1),\qquad j=0,1 .
 \tag{2}
$$
The continuous version uses its correct candidate measure $dp/\log p$, with that real slot omitted from the $b_M$-sum. In all uses $t\to\infty$ for fixed $M$. The implied constant multiplying $1/(M\log M)$ is independent of $M$.

Here are the details of (2). The Brun–Titchmarsh proof for $b_M$ above applies uniformly on any full dyad starting at $z$ and on intervals $[z,z+z^{3/4}]$: divide by the length/log-size prime scale, and the sum is $O(1/(M\log M))+o(1)$, with the error $O(z^{-c})$ for some $c>0$. For the large factors of $p-1$ use their bounded number above the square root of the interval length. The same upper holds for normalized harmonic prime measures on complete dyads. Each fixed external top coordinate in the old local limit shifts the target by $o(1)$ uniformly. Consequently one may sum that coordinate with the extra positive $b_M$ factor using the dyadic estimate. The harmonic mass of a fixed positive-width exponent band is $O(1)$, and the two boundary dyads may be enlarged to full dyads for this upper.

For an inner slot, in the Fourier proof of (2) of the old manuscript replace exactly its normalized harmonic measure by the positive $b_M$-weighted measure. If it is a higher mandatory slot, its total mass on the full dyad is $O(1/(M\log M))+o(1)$. In the low-frequency piece, convolve with the uniformly bounded first-slot density after the cutoff $R=Z^{1/20}$. The remaining normalized measures are probabilities and all the higher shifts are deterministically $o(1)$. This gives the required density upper. If the weighted slot is $q_0$, partition into the same blocks of length $\asymp Z^{3/4}$ used in the old note. In each full block the normalized harmonic $b_M$-weight is bounded by $(C/(M\log M)+o(1))$ times its length divided by $Z$; for a final incomplete block enlarge to a full block. Freeze the kernel at its block endpoint. The error against all blocks is $O(R^2Z^{-1/4})=o(1)$ since the kernel derivative is $O(R^2)$ and the weighted mass is $O(1)$. The endpoint sum of the absolute convolution kernel against the normalized block lengths is $O(1)$ by its integrability and the same freezing estimate under the change of variables $u=Z[-\log(1-1/q)]$ of bounded relative slope; the incomplete block contributes $O(RZ^{-1/4})$. This gives the low-frequency density bound also for $q_0$.

At intermediate frequencies the weighted transform is bounded by its total mass $O(1)$. All other $s-1$ transforms retain the power saving from the earlier prime exponential sum. In its notation take $(s-1)c>D_0+3$, where $D_0>\lambda_1+2$ bounds the reciprocal window sizes by $Z^{D_0}$. This makes the divided-by-window-width Fourier contribution $o(1)$ over $R\le|\xi|\le Z^{D_0+2}$. The remaining tail is $o(1)$ by the same smooth fixed upper test and its rapid transform decay. Thus every required one-sided interval has weighted probability at most its width times $O(1/(M\log M))+o_M(1)$, uniformly over all genuine varying dyads, fixed external coordinates and internal target locations. Integrating the positive smooth upper over the original fixed-ratio distance bins and outer harmonic prime bands gives (2); the endpoint bin and uniform errors are controlled as in the earlier proof. Fixed $j$, $h_B\le H_0$ keep the smooth weight bounded after normalization. There are only finitely many slots.

The packet where the sum of all $b_M(q)$ is at most one has actual and, with the real slot omitted, continuous complement of weight at most the right-hand side of (2) times $V_0(B)$. Choose $M$ so large that these errors are smaller than any preset small fraction of the positive $I_0$ and of the registered $I_1+I_0/4$, for all sufficiently late anchors. On the actual good packet,
$$
 \sigma_{-1}(\operatorname{odd}\phi(m))
 \le \zeta(2) K_0
      \prod_{3\le\ell\le M}(1-1/\ell)^{-1}\,e^2 .
$$
Indeed the Euler product over prime divisors of the old part is at most $\zeta(2)\sigma_{-1}$, the displayed finite product absorbs small new primes, and large new prime divisors have total reciprocal sum at most one. This proves (1).

For the sign claim impose the common condition $\sum_{q\ {\rm added},\,q<p} b_M(q)\le1$ on the *integer* pre-last slots in both the genuine and continuous packets. Both positive registered weights differ from their full common asymptotic by at most the chosen small fraction of $V_0(B)$. Thus their registered difference is $\le-c' V_0(B)$ for some $c'>0$. All selected parents have bounded odd divisor sum by the same Euler product argument. All but an arbitrarily small fraction of the actual registered weight has bounded terminal divisor sum as well, by (2) on the final integer $p$ and allowing total tail sum two. The continuous restriction does not assign an arithmetic divisor sum to a real candidate.

The old $p^\theta$ recovery singles out $B$ uniquely from either kind of terminal; therefore the per-anchor estimates add with no multiplicity charge over any set of admissible anchors. With a fixed external horizon $X$ one can include every complete packet indexed by $t^{\lambda_1}\le X$, giving the lower (and signed upper) against exactly that truncated sum of anchor weights. The anchor chain in the first part proves applicability at every individual $x$, with $H_0=6$, $\epsilon_0=1/10$ eventually, and finite $K_0(x)$. Selecting a subsequence with disjoint time intervals, if desired, is possible since $\log t_{i+1}/\log t_i\to6/5$. Positive weight relative to each of these anchors coexists with their finite total weight. A global growing lower bound from this transfer requires a growing suitably restricted anchor pool.
