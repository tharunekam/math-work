# A sharp empty-square price for direction-dependent ordered counts

Fix any order on the $n$ axes and any base vertex, identified with zero. In direction $i$, let the edge indicator be $g_i(a,b)$, where $a$ and $b$ count the ones strictly before and strictly after $i$. The tables $g_i$ can be unrelated. Let $p,v,f$ be normalized edge density, empty-square density and full-square density, respectively.

If $f=0$, then $2p+v\le 1+O(n^{-1/2})$, with an absolute constant uniform over all the tables. Every point $2p+v=1$ with $0\le p\le1/2$ is attained in the limit by the common-table examples in `ordered_vacancy_price.md`. The weighted cut below proves the square-root rate on every central exterior Hamming layer. In particular any square-free sequence of these profiles with asymptotic density $1/2$ has vanishing vacancy.

## Layer estimate

Write $p_{i,t}$ for the mean of row $i$ on the $t$-subsets of the other $n-1$ axes, and put $p_t=n^{-1}\sum_i p_{i,t}$. For a square in directions $i<j$, select the set of its $t$ one-bits on the $M=n-2$ other axes uniformly. Denote the resulting chance of an empty square by $v_{ij,t}$ and its uniform average over $i<j$ by $v_t$.

Suppose $M/3\le t\le2M/3$, $n\ge8$, and $16\le d\le n$. Then
$$
p_t+p_{t+1}+v_t
\le1+\frac{16}{\sqrt d}+\frac{64n}{d^2}+\frac{16(d+1)}{n-1}. \tag{1}
$$

Put $\theta=t/M$. Index directions from $1$ to $n$. For a row put $u_i(z)=g_i(z,t-z)$ and $w_i(z)=g_i(z,t+1-z)$, extending the tables by zero off their domains. If the other marked direction is later, the two edges have indicators $u_i(Z_i),w_i(Z_i)$. If it is earlier, they have indicators $u_i(Z_i),w_i(Z_i+1)$. Here $Z_i$ counts ones before $i$ off both marked axes. Use $s=0$ for later and $s=1$ for earlier. The corresponding mean of $Z_i$ is $\theta(i-1-s)$.

Call orientation $s$ occupied at $i$ if $u_i(z)w_i(z+s)=1$ for some integer within $d/8$ of $\theta(i-1-s)$. Keep internal axes $i$ with $i-1,n-i\ge d$. For internal $i<j$ with $j-i-1\ge d$, occupancy of $0$ at $i$ and $1$ at $j$ would give a full square. Indeed write $A=i-1,B=j-i-1,C=n-j$ for the three unmarked interval lengths. If $(k,l)$ witness the two occupancies, the required counts in these intervals are $k,l-k,t-l$. They differ from their respective means $\theta A,\theta B,\theta C$ by at most $d/8,d/4,d/8$. All are feasible simultaneously.

Take $c$ to be the largest internal axis occupied in orientation $1$, or $0$ if none exists. Assign orientation $s_i=0$ to internal axes before $c$ and $s_i=1$ to those after $c$. Discard the endpoints and the internal axes $c-d,\ldots,c$. There are at most $3d+1$ discarded axes. With $c=0$, use orientation $1$ throughout the internal axes. Every remaining axis is unoccupied in its assigned orientation. For each remaining separated pair $i<j$ at least one actual orientation agrees with its assigned orientation. The fraction of pairs touching discarded axes or with $j-i-1<d$ is at most $8(d+1)/(n-1)$.

## Moving one count while leaving the other fixed

For a remaining separated pair let $K_A,K_B,K_C$ be the ones in the three intervals above, so $(Z_i,Z_j)=(K_A,K_A+K_B)$. This joint law changes in total variation by at most $9/\sqrt d$ when either one of its two coordinates is shifted by one.

To shift $Z_j$, mark one designated bit from each of intervals $B,C$. Conditional on all interval counts, the chance of observing $(1,0)$ at those bits is $W=(K_B/B)(1-K_C/C)$. Its mean is $\theta(1-\theta)M/(M-1)\ge2/9$. Each interval fraction has standard deviation at most $1/(2\sqrt d)$ under hypergeometric sampling. Consequently $\mathbb E|W-\mathbb EW|\le2/\sqrt d$, by first comparing $W$ with $\theta(1-\theta)$. The joint count law conditioned on $(1,0)$ is within $9/(2\sqrt d)$ of its original law by the density $W/\mathbb EW$. The same holds for $(0,1)$. Swapping the designated bits bijects these two conditional laws while shifting $Z_j$ by one and keeping $Z_i$ fixed. The triangle inequality proves the claim. Designated bits in $A,B$ similarly shift only $Z_i$.

For row $i$ let $H_i=\mathbf1_{\{u_i(Z_i)=w_i(Z_i+s_i)=0\}}$ be its assigned zero pair, whether or not its assigned orientation is the one in the actual square. Unoccupancy implies its assigned double-one probability is at most $64n/d^2$. Indeed the actual mean of $Z_i$ differs from the assigned center by at most one, its variance is at most $n/4$, and $d/8-1\ge d/16$.

The lower edge $u_i(Z_i)$ has mean within $1/\sqrt d$ of $p_{i,t}$. The actual upper edge likewise has mean within $1/\sqrt d$ of $p_{i,t+1}$. To see either bound, in the row-level sample on $n-1$ coordinates condition the other marker to be zero or one in its respective level. Within the block before or after $i$ the row is symmetric. If that block has size $q\ge d$, the covariance of a row flag with the bit equals its covariance with the block fraction. It has magnitude at most $1/(4\sqrt q)$. Each conditioning event has probability at least $1/4$ for the central levels above. Replacing the actual upper argument by $Z_i+s_i$ costs at most another $9/\sqrt d$, by the joint shift estimate. Hence
$$
\mathbb E H_i\le1-p_{i,t}-p_{i,t+1}+11/\sqrt d+64n/d^2.            \tag{2}
$$

Suppose the actual orientation of $i$ agrees with its assignment, and denote the actual orientation of $j$ by $s'_j$. For binary indicators the pointwise bound
$$
2\mathbf1_{\{u_j(Z_j)=w_j(Z_j+s'_j)=0\}}
\le 1+H_j+w_j(Z_j+s_j)-w_j(Z_j+s'_j)
$$
follows from $2\mathbf1_{\{a=b=0\}}\le2-a-b$ and $1-a-b\le\mathbf1_{\{a=b=0\}}$. Multiply by $H_i$ and average. Since $H_i$ depends only on $Z_i$, the difference of the two upper-bit terms costs at most $9/\sqrt d$ by the joint shift. Since $H_iH_j\le H_j$, this gives $2v_{ij,t}\le\mathbb E H_i+\mathbb E H_j+9/\sqrt d$. The case that the actual orientation of $j$ agrees uses the opposite coordinate shift.

For good pairs, insert (2) for both axes. For discarded or close pairs use $2v_{ij,t}+\sum_{h=i,j}(p_{h,t}+p_{h,t+1})-2\le4$. Averaging and dividing by two proves (1).

## Global, perturbed and windowed forms

For a uniformly sampled square $T\sim\mathrm{Bin}(n-2,1/2)$ and $v=\mathbb E v_T$. Also $2p=\mathbb E(p_T+p_{T+1})$, since an edge of a uniform square is a uniform host edge. The probability that $T$ is noncentral is at most $9/(n-2)$ by Chebyshev. Thus (1) bounds $2p+v$ with an additional error $18/(n-2)$. Choosing $d=\lceil n^{2/3}\rceil$ gives the asserted rate for sufficiently large $n$. On any central interval of $w$ consecutive layers the mean of $2p_t+v_t$ obeys (1) with an additional $1/w$ by telescoping the endpoint terms.

Direction-dependent ordered profiles are closed under coordinate restrictions: fixing outside coordinates shifts the two arguments of each remaining table by constants depending on that axis. Define $\varepsilon(b)$ as the absolute layer and noncentral errors above with $d=\lceil b^{2/3}\rceil$, or use the trivial error $2$ in small dimensions. On a uniform $b$-face the chance of any full square is at most $\binom b2 2^{b-2}f$, and both $p$ and $v$ are unbiased under restriction. It follows, for $2\le b\le n$, that
$$
2p+v\le1+\varepsilon(b)+2\min\{1,\binom b2 2^{b-2}f\}.             \tag{3}
$$
In particular $f\to0$ is enough for the sharp limiting price along growing dimensions. For a square-free graph differing on a fraction $\eta$ of host edges from such profiles, apply (3) to the approximants with $f\le4\eta$ and add $6\eta$ for the two density terms. Taking $b\to\infty$ slowly gives $2p+v\le1+o(1)$ whenever $\eta\to0$.

## A weighted cut gives a square-root rate

In fact the error in (1) is $O(n^{-1/2})$, uniformly on all the central exterior layers. Consequently the global price satisfies $2p+v\le1+O(n^{-1/2})$. The proof keeps track of discarded probability mass at the cut and averages the count-shift costs at their actual interval lengths.

Keep the internal rows $2,\ldots,n-1$. Let $Z_i^s$ be the hypergeometric number of ones in a block of size $i-1-s$ in a population of $M=n-2$ bits with $t$ ones. Both orientations exist on these rows. Write
$$
o_i^s=\Pr[u_i(Z_i^s) w_i(Z_i^s+s)=1],\qquad
\phi(h)=\min\{1,16n/\max(1,h)^2\}\quad(h\ge0).
$$
For $i<j$ the two possible conflicting orientations satisfy
$$
\min(o_i^0,o_j^1)\le\phi(j-i-1).                                    \tag{2}
$$
Indeed put $B=j-i-1$. If both events have probability greater than $\phi(B)$, each has a witness within $B/8$ of its own marginal mean by Chebyshev. The chosen witnesses $k,l$ themselves already establish feasibility in the first and last intervals: $0\le k\le i-1$ and $0\le t-l\le n-j$. For the middle interval $|(l-k)-\theta B|\le B/4$ implies $0\le l-k\le B$. Thus all three counts are feasible and give a full square. For small $B$ the bound is automatic.

For any cut $c$ let $L(c)=\sum_{i\le c}o_i^0$ and $R(c)=\sum_{j>c}o_j^1$, over the internal rows. If some left $i$ has $o_i^0>\phi(c-i)$, every right $j$ then has $o_j^1\le\phi(j-c-1)$ by (2) and monotonicity of $\phi$. Otherwise every left $i$ obeys its threshold. Therefore $\min(L(c),R(c))\le\sum_{h=0}^{n-1}\phi(h)=O(\sqrt n)$, the last estimate following by summing ones up to $4\sqrt n$ and the reciprocal-square tail beyond it. Choose the first cut where $L(c)\ge R(c)$, allowing an empty left segment. The difference at this cut is at most two because crossing one row changes it by at most two. Assign orientation $0$ to the left and $1$ to the right. Then
$$
\sum_i o_i^{s_i}=O(\sqrt n).                                         \tag{3}
$$

Here are the error estimates when using these assigned orientations on a real pair. Write $l(q)=1/\sqrt{\max(1,q)}$. The two-designated-bit conditioning proof above gives joint shift cost $O(l(B)+l(C))$ when shifting $Z_j$ alone, and $O(l(A)+l(B))$ when shifting $Z_i$ alone. The proof uses the two separate interval standard deviations; the central-frequency denominator is bounded below. If an interval is empty the trivial unit bound suffices.

Also $\|\mathrm{Hyp}(M,a+1,t)-\mathrm{Hyp}(M,a,t)\|_{\mathrm{TV}}=O(l(a)+l(M-a-1))$. Start with a uniform $t$-subset and designate the next bit after the $a$-set. Conditional on this bit being zero the two counts agree. Conditional on one, the two laws differ by shifting $\mathrm{Hyp}(M-1,a,t-1)$ by one. For $n\ge10$, the proportion $(t-1)/(M-1)$ on central layers is bounded away from zero and one. Apply the same two-bit swap proof inside the remaining $a$ positions and their complement, using the trivial bound if either block is empty. Bounded $n$ is absorbed by the absolute constant.

It follows that on each real pair involving internal $i$, its assigned zero-pair probability is at most
$$
1-p_{i,t}-p_{i,t+1}+o_i^{s_i}+O(l(i-1)+l(n-i)).
$$
Indeed for the assigned orientation used with its own reference count this follows by the two one-bit conditioning estimates from the proof of (1), applied with the actual block size. Changing from the reference-count distribution to that of the actual pair changes the expectation of the zero-pair indicator by the preceding adjacent-block estimate. Shifting a positive block size down by one in these estimates changes its $l$ bound by at most a fixed factor.

For every ordered internal pair at least one of the actual orientations agrees with its assigned orientation. Apply the same pointwise zero-pair inequality and joint shift as in (1). The average of $o_i^{s_i}+o_j^{s_j}$ is $O(n^{-1/2})$ by (3). The average errors from any of $l(A),l(B),l(C)$ or from an endpoint rank are likewise $O(n^{-1/2})$: each possible interval size occurs in at most $n$ pairs, and $\sum_{h\le n} l(h)=O(\sqrt n)$. Two endpoint axes affect only $O(1/n)$ of the pairs. Thus
$$
p_t+p_{t+1}+v_t\le1+O(n^{-1/2})
$$
on every central layer, as asserted. This gives the same improvement on a central window with just the additional endpoint error $1/w$.

## Diffuse directional weights for hereditary prices

Let $\pi_i\ge0$ sum to one, $p_\pi=\sum_i\pi_i p_i$, $\pi_*=\max_i\pi_i$ and $v_\pi=\sum_{i\ne j}\pi_i\pi_jv_{ij}$, with zero contribution on the diagonal. For any hereditary cube graph class with $2p+v\le1+e(m)$ in dimension $m$,
$$
2p_\pi+v_\pi\le1+e(m)+1/m,\qquad 2\le m\le1/\pi_*.                 \tag{4}
$$
To prove this put $s_i=m\pi_i$. Round to indicators $Y_i$ with sum $m$, means $s_i$ and $\mathbb E Y_iY_j\le s_i s_j$ for $i\ne j$. While two coordinates are strictly fractional, move them in opposite directions by a random signed amount, choosing the two boundary-reaching endpoints with probabilities preserving the conditional means. Their own product decreases in expectation by the variance of the step. Every other pair product is unchanged in conditional expectation. At least one more coordinate becomes integral at each step and a lone fractional coordinate is impossible because the sum is integral.

The chosen axes and uniformly frozen outside bits give an $m$-face whose mean edge density is $p_\pi$. Its expected vacancy is the sum of $\mathbb E Y_iY_j\,v_{ij}/(m(m-1))$ over ordered distinct pairs. The nonnegative deficits $s_i s_j-\mathbb E Y_iY_j$ sum to $m-\sum_i s_i^2\le m$. Thus $v_\pi$ is at most the expected face vacancy plus $1/m$. Taking expectations proves (4). In the present ordered class this gives $2p_\pi+v_\pi\le1+O(\sqrt{\pi_*})$ by taking $m=\lfloor1/\pi_*\rfloor$. This transfer also applies to any price $ap+bv$ with $b\ge0$, adding $b/m$ to its uniform $m$-face bound.

## Exponential upper tails for degrees at individual vertices

For the same square-free class, put $s(x)=n^{-1}\sum_i f_i(x)$ at a uniform vertex. There are absolute $c,C>0$ such that for $0<\epsilon\le1/2$,
$
\Pr\{s(x)\ge1/2+\epsilon\}\le\frac{C}{\epsilon}\exp(-c\epsilon^3 n).
\tag{5}
$
This holds for unrelated directional tables and without a hypothesis on their mean density.

First consider a contiguous block of $l$ axes with exterior bits fixed. Its rows still have direction-dependent ordered count tables because each exterior count adds a constant to the relevant argument. Conditional on $t$ ones in the block, its mean retained degree divided by $l$ equals
$
(t/l)p_{t-1}+(1-t/l)p_t.
$
Terms with zero weight are omitted. Indeed an axis bit equals one with probability $t/l$ and its own row ignores that bit. For $t/l\in[2/5,3/5]$ and $l\ge10$, the exterior layer $t-1$ is central in dimension $l$ and the weighted-cut estimate bounds $p_{t-1}+p_t$ by $1+C_0/\sqrt l$. Since the two densities lie in $[0,1]$, their displayed weighted average is at most $1/2+C_0/\sqrt l+|t/l-1/2|$ after enlarging $C_0$. For other proportions the bound by one suffices when the last term has coefficient five. Small blocks are covered by increasing $C_0$. The block average therefore always obeys
$
\tfrac12+C_0/\sqrt l+5|t/l-1/2|.                                  \tag{6}
$

Choose a list of $k\ge1$ axes, allowing repetitions. Reveal the bits at its distinct marked positions and the counts $t_j$ of ones in the nonempty intervening intervals, of lengths $l_j$. These statistics determine every sampled row, since they determine its two ordered counts. Within an interval, averaging over unrevealed exterior bits does not change (6). Thus the conditional mean of $s$ is at most
$
\tfrac12+\frac{k}{2n}
  +C_0\sqrt{(k+1)/n}+\frac5n\sum_j|t_j-l_j/2|.
\tag{7}
$
For a fixed list the final sum has expectation at most $\sqrt{(k+1)n}/2$ by Cauchy--Schwarz. Changing one root bit changes this sum by at most one. Therefore the chance that it exceeds its expectation by $\epsilon n/20$ is at most $\exp(-\epsilon^2 n/200)$ by the bounded differences inequality.

Take $k=\lfloor c_0\epsilon^2 n\rfloor$ with absolute $c_0>0$ sufficiently small that the deterministic terms above, including five times the expectation divided by $n$, are at most $\epsilon/4$ when $k\ge1$. Also take $c_0\log2\le1/400$. Put $a=1/2+\epsilon/2$, $t=1/2+\epsilon$. For every list its row product is measurable from the revealed statistics and lies in $[0,1]$. Thus its expectation after multiplication by $s-a$ is at most $\exp(-\epsilon^2 n/200)$. Averaging independent uniform marked choices gives
$
\mathbb E[(s-a)s^k]\le\exp(-\epsilon^2 n/200).
$
On $s<a$ the absolute negative contribution is at most $a^{k+1}$. Hence the desired probability is at most
$
\frac2\epsilon\left[a(a/t)^k+t^{-k}\exp(-\epsilon^2 n/200)\right].
$
Here $a/t\le\exp(-\epsilon/2)$, and $t^{-k}\le2^k$. These give (5), enlarging $C$ when $k=0$ or when taking the integer part.

For weights $\pi$, take $m=\lfloor1/\pi_*\rfloor$ and use the same random fixed-size subset with marginals $m\pi_i$. Conditional on $x$, its sample mean has expectation $s_\pi(x)$. If $s_\pi(x)\ge1/2+\epsilon$, the sample mean is at least $1/2+\epsilon/2$ with probability at least $\epsilon/2$ by its range $[0,1]$. For any realized sample and frozen exterior bits the remaining graph is in the same class. Applying (5) gives
$
\Pr\{s_\pi\ge1/2+\epsilon\}\le\frac{C'}{\epsilon^2}
   \exp(-c'\epsilon^3\lfloor1/\pi_*\rfloor).
$
For arbitrary graphs with rowwise approximants in this square-free ordered class, a positive upper tail of mass $q$ at $1/2+\epsilon$ costs at least $(\epsilon/2)(q-o(1))$ in direction-weighted mean Hamming edits as $\pi_*\to0$. This follows by Markov's inequality at threshold $\epsilon/2$ for the difference of the two incident degree fractions.

The result uses the same ordering for every row. No density-preserving restriction to this class is known for unrestricted square-free graphs.

Run `node direction_dependent_vacancy_price.js` and compare stdout with `direction_dependent_vacancy_price.json`. The replay checks the two conditioning bijections on 1,487 three-interval laws and enumerates all direction-dependent count tables through the four-cube. The finite census permits nonzero finite-size error in the asymptotic price. The replay also checks 348,176 compatible finite cut tables, 25,192 adjacent-block count identities, and 57,544 pairwise rounding inequalities.
