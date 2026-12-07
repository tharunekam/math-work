# Independent review of the logarithmic gauge estimate

The proposed proof gives $N(E_n,h)\ll_n 1/[h\log(1/h)]$ for each uniform class of positive finite derivative points. I checked the two prefix estimates, the conditioning and the passage to Hausdorff measure. Here and below all finite prime selections stop strictly before the cutoff prime $Z$.

## From proximity to a restricted path

The separation set $D_n\subset[0,1]$ is compact, so proximity at distance at most $2/Z$ supplies an actual centre if the set is nonempty. For $d<W=\sqrt Z$, separation is uniformly greater than $4/Z$ as soon as $Z$ is sufficiently large for $n$. Applying this first to $m$ rules out $m<W$. For an intermediate product $d<W$, monotonicity $r_d\ge r_m\ge x-2/Z$ forces $r_d>x$. Consequently

\[
r_d-r_m\ge \frac{1}{2nd\log(2d)},\qquad
r_d-r_m\le\sum_{q\ge p,\ q<Z} B_q/q
\]

where $p$ is the next selected prime. This includes $d=1$. For $2^J\le p<2^{J+1}$ beyond the last bad bin, the right side times $p$ is at most $2\sum_{l\ge0}2^{-l}(J+l+1)=4J+8$. Inverting $p/\log(2p)\ll_n d\log(2d)$ gives $p\ll_n d\log^2(2d)$. Indeed the ratio of $A d\log^2(2d)/\log(2Ad\log^2(2d))$ to $d\log(2d)$ tends uniformly to infinity with $A$, using $\log(2Ad\log^2(2d))\le\log A+3\log(2d)$. The bin truncated at $Z$ obeys the same bound.

## Conditioning and independent domination

Let $H$ be the proximity event, $L=j$ the event that the last bad bin is $j$, and $\mathcal F_j$ the bits up to the end of bin $j$. On $H\cap\{L=j\}$, when the known product $a<\sqrt W$, the future relative product must cross $W/a$ subject to the threshold $C_n a d\log^2(2ad)$ at every previous relative product $d$. Call this crossing event $T_a$. The inclusion $H\cap\{L=j\}\subseteq\{j\text{ bad}\}\cap T_a$ is the reason one may apply an unrestricted, independent future law given $\mathcal F_j$. It does not require independence given $L=j$.

Couple each future Bernoulli selection to the positivity of the corresponding geometric valuation. Prepending independent omitted prime coordinates and raising exponents preserves successful paths. Every added smaller active prime prior to the next original prime is at most that original prime, and the threshold increases with the preceding product. The coupling works from any deterministic cutoff, including one larger than the starting threshold, since a successful original path must already admit its first selected prime. Extending coordinates beyond $Z$ preserves the finite crossing.

For the counting proof, Proposition 1 of Pomerance and Weingartner bounds the count up to $x$ in $\mathcal B_{z\theta}$ with largest prime at most $y$ by $O_\theta(x\log(2z)e^{-\log x/(3\log y)}/\log x)$. Here one fixed base $\theta(d)=2d[\log(2d)/\log 2]^2$ suffices with $z\ll_n a\log^2(2a)+1$. For $U\le b<2U=x$, the exact geometric prefix through $P^+(b)$ has probability $M(P^+(b))/b$, where $M(v)\ll1/\log v$. In the slice $2^{-i-1}\log x<\log P^+(b)\le2^{-i}\log x$, the sum of such probabilities is $O_n(2^i e^{-2^i/3}\log(2a)/\log^2 x)$. Summation over slices and dyadic $U\ge W/a$ gives $O_n(\log(2a)/\log(W/a))$. This countable union bound covers arbitrary crossing overshoots and infinite dense paths. The paper defines the multiplier explicitly in the line preceding its proposition. [Pomerance and Weingartner, Proposition 1, p. 5](https://arxiv.org/pdf/2007.11062#page=5)

The elementary martingale proof in `dense-prefix-stopping.md` also gives the required estimate. For each fixed crossing threshold its stopping time is bounded in number of tested primes. Geometric exponents may give an unbounded product overshoot, but the stopped logarithm is integrable. At the crossing prime $p$, $M\ge\max(\log d,\log X-\log p)-O(1)$ follows from $dp^{V_p}\ge\max(dp,X)$. On failure the last compensator is exactly $A(\theta_t(d))$. The preliminary crossing estimate is uniform in the auxiliary threshold $\exp u$, and its integral over $u>T$, after division by $T+u$, is bounded uniformly for $T\ge\log4$. These facts validate the refinement of the expected failure deficit.

## Summation and covering

For $a<\sqrt W$, one has $\log(W/a)>\tfrac12\log W$. For $a\ge\sqrt W$, the trivial probability bound suffices since $1\le2\log(2a)/\log W$. The path with no bad bin uses $a=1$ and the entire unconditional crossing estimate. The remaining paths cost at most a constant times $\sum_j\mathbb E[\mathbf 1_{\{j\ \mathrm{bad}\}}\log(2a_j)]/\log W$. The portion of $\log a_j$ before bin $j$ is independent of that bin and has expectation $O(j^2)$. The within-bin portion is bounded by $(j+1)\log(2) K_j$. From $\mathbb E 2^{K_j}\le e$ one gets both $\Pr(j\ \mathrm{bad})\ll2^{-j}$ and $\mathbb E[K_j\mathbf1_{\{j\ \mathrm{bad}\}}]\ll2^{-j/2}$. This proves the required summability uniformly in $Z$.

The prior prime jump uses the half-open interval $[x,xZ/(Z-1))$, contained in the closed radius-$2/Z$ interval for $x\in[0,1]$ and $Z\ge2$. Each centre therefore contributes at least $1/(nZ)$ mass to its ball. A maximal $5/Z$-separated family gives disjoint such balls, all within the tested neighborhood of $D_n$. The total probability bound controls its cardinality by $O_n(Z/\log Z)$. Its radius-$5/Z$ balls cover the class. Choosing a prime between $10/h$ and $21/h$ gives the asserted covering bound for all sufficiently small $h$. Thus each class has finite Hausdorff measure for $h\log(1/h)$ and zero measure for every gauge $o(h\log(1/h))$. The two endpoints form a finite set of zero measure for these gauges. The root question of whether a positive finite derivative exists remains open.
