# Matching deficits persist for moving bands of near-equal sums

Let $h\ge2$, $r=h+1$, and let $a_1<a_2<\cdots$ be a nonnegative ordinary integer $B_h$ sequence. Fix any nondecreasing function $W:\mathbb N\to[0,\infty)$. Let $M_n$ be the largest size of a matching of disjoint $r$-element subsets of the first $n$ sites whose sums lie in one interval of width $W(n)$. The interval may be chosen independently at each rank. Write $s_n=n-rM_n$ and $S_n=\sum_{i\le n}a_i$. Then
$$
                \sum_{n\ge1}\left(\frac{s_n}{n^2}
                         +\frac{W(n)}{n^{h+1}}\right)=\infty .
$$
For example, for *every* choice $W(n)\ll n^h/(1+\log n)^{1+\epsilon}$ with $\epsilon>0$ and $W$ nondecreasing, the optimal missed fractions $s_n/n$ have divergent harmonic sum. The exact-sum version and the finite comparator separation used here are in *AllRankFourSumDeficits.md*.

## Constructing overlapping-rank bounds from disjoint charges

Suppose both series converge. Extending a prefix preserves any existing matching and cannot shrink the allowed width, so $s_{n+1}\le s_n+1$. If $s_n\ge\eta n$ at arbitrarily large ranks, then for each such rank the preceding interval of length $\eta n/2$ has $s_i\ge\eta n/2$. Selecting disjoint such intervals contradicts convergence. Thus $s_n/n\to0$. Monotonicity of $W$ also gives $W(n)=o(n^h)$ and
$$
                  \sum_{k\ge1}2^{-kh} W(2^k)<\infty ,
$$
by restricting its series to the following dyadic interval for each $k$.

Choose an optimal matching at each sufficiently large $n$ and write $\ell_n$ for the largest covered rank. Then $n-s_n\le\ell_n\le n$. The edge containing $a_{\ell_n}$ has sum at least $a_{\ell_n}$. Every matching edge therefore has sum at least $a_{\ell_n}-W(n)$. All the edges lie completely inside the $\ell_n$-prefix. Hence
$$
                 a_{\ell_n}\le \frac{r S_{\ell_n}}{\ell_n-s_n}+W(n)
$$
whenever the denominator is positive.

For *each* large terminal $N$, build a finite decreasing chain by replacing $n$ by $u=n-2(s_n+1)$ until reaching a fixed initial interval. For all sufficiently large indices the decrement is positive and less than $n/2$. The blocks $[u,n)$ in a chain are disjoint. Each satisfies
$$
     \sum_{i=u}^{n-1}\frac{s_i+1}{i^2}\ge
                    \frac{(s_n+1)^2}{4 n^2}.
$$
For $s_n\ge1$ sum $s_{n-j}+1\ge s_n-j+1$ over $1\le j\le s_n$; for $s_n=0$ keep the last term. The global series therefore pays for all the squared relative steps, uniformly in $N$.

The covered endpoints are strictly ordered, since $\ell_n\ge n-s_n>u\ge\ell_u$. Their gap $L=\ell_n-\ell_u$ is at most $2(s_n+1)+s_u$. Put $v=\ell_n$, $\theta=L/v$, and $\varepsilon=s_n/v$. For large chain indices $u\asymp n\asymp v$. Both $\theta,\varepsilon$ tend to zero uniformly as the indices tend to infinity, and
$$
                \sum_{\rm chain}(\theta^2+\theta\varepsilon)\le C
$$
for a bound independent of $N$. Indeed each term is at most a fixed multiple of $(s_n+1)^2/n^2+(s_u+1)^2/u^2$, and at most two adjacent steps use any one charge. A possible terminal uncharged term lies in a fixed finite interval.

## Growth along all the finite chains

Monotonicity gives $S_v-S_{v-L}\le L a_v$. The covered-endpoint bound gives the recurrence
$$
          (1-r\theta/(1-\varepsilon)) S_v
                       \le S_{v-L}+L W(n).
$$
Choose the fixed initial cutoff large enough that $r\theta/(1-\varepsilon)\le1/2$ along the remaining chain. After division by $v^r$, the coefficient multiplying $S_{v-L}/(v-L)^r$ is
$$
 \frac{(1-\theta)^r}{1-r\theta/(1-\varepsilon)}
                    \le \exp(C_r(\theta^2+\theta\varepsilon)).
$$
This follows by the second-order Taylor estimate for $-\log(1-z)$ on $[0,1/2]$. Products of these factors on any subchain are uniformly bounded, and the added normalized error per step is at most $2L W(n)/v^r$.

For chain endpoints $v\in[2^k,2^{k+1})$ one has $n\le2v$ for all large indices. The intervals $(v-L,v]$ are disjoint and their lengths in this group sum to at most $2^{k+1}$. The contribution of this entire group to the additive error is at most $4 W(2^{k+2})/2^{kh}$. Summing the dyadic estimate proves $S_{\ell_N}=O(\ell_N^r)$ uniformly in the arbitrary terminal $N$. The covered-endpoint inequality and $W(N)=o(N^h)$ now give $a_{\ell_N}=O(N^h)$. Taking starting endpoints $N=2m$ shows $a_m=O(m^h)$ at every rank, because $\ell_{2m}\ge m$ eventually.

## Contradiction at a cubic-price peak

The finite area defect for $B_h$ gives fixed positive $\delta,\gamma$ and arbitrarily late $n$ for which
$$
             r S_m/m \le (1-\gamma)a_n
             \quad\text{for }(1+\delta)n\le m\le(1+2\delta)n .
$$
This is the finite-price peak conclusion of *AllRankFourSumDeficits.md*; $a_n\gg_h n^h$ holds by elementary $h$-sum counting. Uniformly in this annulus, $W(m)\le\gamma a_n/2$ eventually. If a proposed band's upper endpoint is less than $a_n$, the complete newest block of sites is missed. If it is at least $a_n$, each of its edges has sum at least $(1-\gamma/2)a_n$, so the covered fraction is at most $(1-\gamma)/(1-\gamma/2)<1$. Consequently a fixed positive fraction of sites is missed on each of infinitely many disjoint positive-width logarithmic intervals. This contradicts $\sum s_n/n^2<\infty$.

The same band modification applies to the local finite-cap theorem in the predecessor. It suffices on each test interval that the width be smaller than the fixed price-area margin times $n^h$. The present divergence result allows widths and rows with no a priori global cap. It does not supply a near-perfect-band matching under a general cubic cap.

## The adaptive cost and its order-statistic form

The stronger condition allows all thresholds to vary arbitrarily with the data, and applies even when the candidate is merely a subset of sites. For a nonempty subset $C$ of the first $n$ sites put
$$
      b(C)=\left(\max C-\frac r{|C|}\sum_{a\in C}a\right)_+,\qquad
      e_n=\min_{C\subset A_n}\left(n-|C|+\frac{b(C)}{n^{h-1}}\right).
$$
Set $b(\varnothing)=0$. Then, for every infinite ordinary integer $B_h$ sequence,
$$
                            \sum_{n\ge1}\frac{e_n}{n^2}=\infty .
$$
The minimum can be computed using only consecutive intervals of ranks, together with the empty candidate. At fixed cardinality and largest rank the largest possible sum is realized by the consecutive ranks ending at that endpoint, which minimizes $b(C)$.

If $C$ is partitioned into $r$-tuples with totals $t_1,\dots,t_j$, then $\max C\le\max_i t_i$ by nonnegativity, and $r\sum C/|C|$ is exactly the average of the totals. Thus $b(C)$ is at most their largest total minus their mean, which is at most their width. In particular even optimizing **both the matching and its width jointly at each rank**, with no monotonicity requirement, gives
$$
      \sum_n\frac1n \min_{\mathcal M}
        \left(1-\frac{r|\mathcal M|}{n}
           +\frac{\max_i t_i-\mathrm{mean}_i t_i}{n^h}\right)=\infty .
$$
The empty matching has cost one in these units. This contains the earlier bandwidth theorem and permits arbitrary nonmonotone allowances $W(n)$ satisfying $\sum W(n)/n^{h+1}<\infty$.

To prove it, keeping any old candidate $C$ at the next rank shows $0\le e_{n+1}\le e_n+1$. If $\sum e_n/n^2$ were finite, the one-sided slope argument would give $e_n/n\to0$. For each fixed terminal $N$, use backward steps $u=n-2(\lceil e_n\rceil+1)$. The blocks are disjoint. They pay a fixed positive multiple of $(\lceil e_n\rceil+1)^2/n^2$ from their true ledgers $\sum_{u\le i<n}(e_i+1)/i^2$. Indeed, writing $k=\lfloor e_n\rfloor$, use $e_{n-j}\ge e_n-j$ for $1\le j\le k$, giving a triangular sum at least $k(k+1)/2$; for $e_n<2$ the last term alone pays a fixed positive constant before division by $n^2$. All sums and comparisons are uniform in the starting rank $N$.

At an optimal nonempty $C$ for $n$, its actual missed count $s$ obeys $s\le e_n$, and $b(C)\le n^{h-1}e_n$. Write $v$ for its largest rank. Then $n-e_n\le v\le n$, and
$$
                    a_v\le\frac{rS_v}{v-e_n}+n^{h-1}e_n .
$$
Indeed its cardinality is $n-s\ge v-e_n$ and its actual mass is at most $S_v$. For the next chain endpoint $v'$ the relative jump $\theta=(v-v')/v$ is positive and bounded by $[2(\lceil e_n\rceil+1)+e_u]/v$. The earlier product recurrence now uses $\varepsilon=e_n/v$. The normalized additive error is at most $2(v-v')n^{h-1}e_n/v^{h+1}\ll_h \theta e_n/n$, already bounded by a fixed multiple of the two adjacent squared charges. Both the product and sum of errors are uniformly controlled by the single series. It follows that $S_v=O(v^{h+1})$, and $a_v=O(n^h)$ using $e_n/n\to0$. Starting at $N=2m$ bounds $a_m=O(m^h)$, exactly as above.

On each locally capped forced annulus we know $rS_m/m\le(1-\gamma)a_n$. For any $C\subset A_m$, if it misses less than $\rho m$ sites with $\rho<\delta/(1+2\delta)$ then it includes some site of rank at least $n$. It has mean at most $S_m/((1-\rho)m)$. Taking also $\rho<\gamma/2$ proves
$$
    b(C)\ge a_n\left(1-\frac{1-\gamma}{1-\rho}\right)
           \gg_{h,D} m^h .
$$
Thus $e_m/m$ has a fixed positive lower bound on all those ranks, contradicting the assumed finite series. This also proves the positive lower logarithmic proportion for the *jointly optimized* cost on every long locally capped segment.

For comparison, the monotone integer row $a_n=n^h$ has $b(A_n)=0$ at every rank: the right-endpoint Riemann sum of $u^h$ is at least its integral. The $B_h$ input excluding this behavior is the signed representation bound in the finite comparator argument. The subset statement isolates that contribution without assuming any additional lower bound for near-perfect four-sum incidences.
