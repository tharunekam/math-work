# Uniform per-row adaptive guard-query capacity at a fixed vacancy price

Written mathematics and exact finite replay, not a kernel certificate. The preceding guard_fiber_cover_radius.md excludes nearly data-independent guard fibers under hypothetical positive priced surplus. This extension allows distinct, adaptively chosen ordinary data-coordinate bits for each fiber. In contrast to the marked-direction query bound in rooted_row_density_laws.md, it is uniform in a *specified* row, including directions chosen from a vanishing exceptional set. It uses priced near-optimality and is not claimed to improve that earlier sharp bound for uniformly random marked directions.

Let $H$ be square-free on $Q_n$, $P(H)=p(H)-\lambda v(H)$, $\lambda\ge0$, and $L_d(\lambda)$ the maximum normalized score on $Q_d$. Fix one direction $i$ and its uniform physical edge, represented by a vertex with $i$-bit zero. Write $X$ for the occupation bit. A decision tree knows $H,i$ and queries at most $r\le n-3$ distinct transverse coordinates. It may choose each next coordinate from previous answers, and may have independent randomness. Pad each deterministic tree to exactly $r$ distinct queries (the final decision is unchanged). The leaves partition the transverse cube into coordinate subfaces of dimension $m=n-r-1\ge2$, each of probability $2^{-r}$. After freezing the queried bits, there is a leaf $(m+1)$-cube with row $i$, and its two data layers $H_{t,0},H_{t,1}$ of dimension $m$. Denote the posterior of the occupation bit in the padded tree by $g_t$.

Put $\lambda'=\lambda(m-1)/m$, $L=L_m(\lambda')$, and
\[
 a_t=L-\frac{P_{\lambda'}(H_{t,0})+P_{\lambda'}(H_{t,1})}2,\qquad A=\mathbb E_t a_t .
\]
These deficits are nonnegative and the common graph of the two layers is square-free with vertex cover equal to the omitted guard sites. As in (2) of guard_fiber_cover_radius.md,
\[
 h_m(1-g_t)\ge L-1/2-a_t,
 \quad h_m(q)=q-\frac{mq^2-q}{4(m-1)}.
\]
Choose $0<\beta\le1/2$ with $h_m(\beta)\le L-1/2$, and let $c=h'_m(\beta)>0$. Concavity gives $g_t\le1-\beta+a_t/c$. Thus
\[
 \mathbb E_t(g_t-(1-\beta))_+\le A/c,\qquad
 (1-\beta)\mathbb E_t\min(g_t,1-g_t)\ge\beta p_i-A/c.       \tag{1}
\]
The second is (4) of that note with the two-layer deficit average $a_t$. The posterior mean is exactly $p_i$, the global density of the marked row, by the partition of its physical edges. Both inequalities persist without padding: the positive part is convex and the Bayes error is concave under conditional expectation. Independent randomness is handled by conditioning on the seed.

## Uniform bound on the adaptive score erosion

The key is that the two data layers need not be close to absolute optimality in each leaf. Consider any square-free parent of dimension $d\ge3$ with density $p$, vacancy $v$, row density $p_j$ and mean incident-pair vacancy $b_j$. If a transverse bit $j$ is queried and its value is fair conditional on previous answers, the averages over its two child graphs are exactly
\[
 \bar p'=\frac{dp-p_j}{d-1},
 \qquad
 \bar v'=\frac{dv-2b_j}{d-2}.
\]
This is just the count of remaining edges and squares. Both $p_j,b_j$ lie in $[0,1]$, so for the *same fixed* price $\lambda$ the expected score decrease is at most
\[
 P_\lambda(\text{parent})-\mathbb E P_\lambda(\text{child})
 \le\frac1{d-1}+\frac{2\lambda}{d-2}.
\]
It holds for every parent and every choice of $j$, regardless of the adaptive rule. Conditional expectations telescope for the $r$ queries and one additional freeze of direction $i$, ending with the uniform data layers of dimension $m$. Since $\lambda'\le\lambda$, replacing the final price by $\lambda'$ only increases their scores. Consequently
\[
 A\le B_{n,r}:=L_m(\lambda')-P(H)
            +(r+1)\left(\frac1m+\frac{2\lambda}{m-1}\right).           \tag{2}
\]
This is a finite bound with no assumption on absolute deficits. The upper price shift $L_m(\lambda')-L_m(\lambda)$ is at most $\lambda/m$, since vacancy belongs to $[0,1]$. Thus on any normalized priced-near-maximizing sequence, $P(H)-L_n(\lambda)\to0$, with $r=o(n)$, the right side of (2) tends uniformly to zero. This uses only convergence of the decreasing maxima $L_n(\lambda)$, not a rate or cofinal absolute facet stability.

Suppose hypothetically $L(\lambda)=1/2+\delta$ with $\delta>0$. For every fixed $0<\gamma<\delta$ use $\beta=2-2\sqrt{1-\gamma}$; uniform convergence of $h_m$ permits the hypothesis of (1) for all large $m$. The parity-sensitive nonlinear refinement of guard_fiber_cover_radius.md instead permits the strictly larger $\beta$ defined by $\beta\sqrt{1-\beta/2}=\gamma$, with a uniform $o(1)$ added to the numerator error. Consequently the upper posterior tail above $1-\beta$ vanishes in mean and every such decision tree predicting the marked edge has
\[
 \Pr(\widehat X\ne X)\ \ge\ \frac{\beta}{1-\beta}p_i-o(1).              \tag{3}
\]
The error is uniform in the choice of marked direction, graph, tree, and input distribution over independent random seeds, subject to the same normalized score gap and sublinear depth cap. For expected query count $d_n=o(n)$ rather than a worst-case cap, truncate at $r_n=\lceil\sqrt{n(d_n+1)}\rceil=o(n)$, and charge an additional error of at most $d_n/r_n=o(1)$ to the truncated paths. Thus (3) holds for expected sublinear query cost as well. No assertion about nonlinear arbitrary-bit oracle queries or adaptive affine parity queries is made.

In an exact priced optimizer, replacing the marked row by a transverse parity row removes every incident vacancy and is always square-free. The raw score gain per crossing site is $1/2-p_i+2\lambda b_i$, so $p_i\ge1/2$ for *every* direction. Hence even a single adversarially chosen row has limiting error at least $\beta/[2(1-\beta)]$ against sublinear-depth coordinate decision trees. This differs from the earlier marked-direction prediction obstruction, which averages over all $n$ directions and can lose information on an adversarially chosen $o(n)$ subset. For a merely normalized near-optimal graph the conclusion (3) still holds, but $p_i$ need not be bounded below for every direction.

## Guard blocks with different adaptive models on each fiber

Let $I$ be any set of $k=o(n)$ guard directions. Suppose a proposed guard pattern predicts each physical edge in direction $i\in I$ by first observing the other $k-1$ guard bits (the guard-site edge), then using an arbitrary decision tree of depth $r=o(n)$ querying data bits. The tree and its leaf labels may depend on the guard-site edge. This is a decision tree for the fixed row $i$ with total depth $k-1+r=o(n)$, so (3) applies to each such row separately with the same error. Summing, the normalized physical guard edit distance is at least
\[
 \frac{\beta}{1-\beta}(k/2+s)-o(k)
\]
in crossing-site units, where $s=\sum_{i\in I}(p_i-1/2)$. At exact global priced maxima, or absolute-near-optimality with $D=o(1)$ by the parity competitor, this is at least $(\beta/[2(1-\beta)]-o(1))k$. The comparison model need not be square-free. In particular this obstruction covers different private coordinate sets, adaptive private coordinate queries, and selectors on all other guard bits. Letting $\gamma\uparrow\delta$ yields the stronger limiting nonlinear coefficient in the previous note.

The result is conditional on hypothetical positive limiting priced surplus and does not rule out guard fibers that require linear data-coordinate complexity. It does not produce a profitable unrestricted repair or prove CofinalSparseWitnesses.

## Replay

The companion JS independently constructs all 2,902 square-free Q3 graphs, 48 sampled Q4 graphs and 48 sampled Q5 graphs. It checks every marked row and every full-depth coordinate tree through depth two allowed by $m\ge2$; the second queried coordinate can depend on the first answer. For each leaf it directly builds both physical data layers, counts their vacant and retained faces, and checks the exact score erosion and posterior/error inequalities using BigInt rational arithmetic. It uses $L=3/4$ as a valid upper bound on the data-layer scores at the tested prices; the proof of (1)--(2) works with this bound too, without using it as an assertion about the asymptotic priced maximum. The replay covers the quadratic-capacity formula; the nonlinear improvement is written only. Result: 19,314 trees (5,760 genuinely adaptive), 46,770 leaves, 93,540 data layers, 77,256 score erosion checks and 155,472 each of posterior tail and Bayes-error checks. Q4/Q5 are not exhaustive. Pinned branch-triggered run 48655805139 at b1ad31384572b0e63cc094b6848a748fa81fef08 was in progress at this checkpoint. No kernel certificate or root solution.

### Pinned replay receipt

Run 48655805139 completed successfully. The source, expected output and actual output SHA-256 were independently checked, along with the downloaded artifact ZIP digest, CRC, receipt equality and exact output. See `receipts/48655805139-recovered-20261210.json` and `receipts/20261210-guard-adaptive-query-audit.json`. No root or new kernel certificate is claimed.
