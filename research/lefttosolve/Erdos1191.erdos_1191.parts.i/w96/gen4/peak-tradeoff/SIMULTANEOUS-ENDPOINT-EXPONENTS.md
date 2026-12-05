# Simultaneous endpoint exponents for one perfect difference set

For a set $A\subseteq\mathbb N_0$ with every positive difference represented at most once, write
$$
 F_\beta(N)=\#\{1\le d\le N:\ d=y-x,\ x,y\in A,\ x<d^\beta\},\quad
 Q_A(\beta)=\limsup_{N\to\infty}\frac{F_\beta(N)}{N^{(1+\beta)/2}}.
$$
The lower constructions use the strict inequality. All upper estimates also hold with $x\le d^\beta$. For a perfect difference set the lower endpoint is exactly $a_d-d$ in Erdős 1194. Define $E_A=\{\beta\in(0,1):Q_A(\beta)>0\}$ and $G_A=\{\beta\in(0,1/2):Q_A(\beta)\ge 2^{-1-\beta/2}\}$.

Let $h$ be a continuous increasing Hausdorff dimension function with $h(0)=0$, $h(t)>0$ for $t>0$. The divergent half assumes that $h(t)/t$ is monotone sufficiently near zero.

1. If $\sum_{n\ge1}h(2^{-n})<\infty$, every Sidon set satisfies $\mathcal H^h(E_A)=0$.
2. In any prescribed finite Sidon prefix, including its absent integers through the cutoff, there exists a single perfect difference set $A$ such that for **every** such $h$ with divergent series and every nonempty open $J\subset(0,1/2)$,
   $$
     \mathcal H^h(G_A\cap J)=\infty .
   $$
   The same set $A$ works across this uncountable collection of gauges. The original exceptional set contains one fixed limsup of intervals, independent of $h$.

Thus the Hausdorff dimension is zero for every ruler, while the logarithmic Hausdorff size can reach the exact convergence boundary. For example $h_q(t)=(\log(1/t))^{-q}$ has cutoff $q=1$. The smaller gauge $1/(\log(1/t)\log\log(1/t))$ still has divergent series. The witness's good-exponent set is consequently not even $\sigma$-finite in $\mathcal H^{h_1}$ in any such interval, since the smaller gauge gives zero measure to every set of finite $\mathcal H^{h_1}$ measure. These gauges need only have the indicated values near zero.

The [moving endpoint theorem](NEAR-MINIMAL-ENDPOINTS.md) gives the underlying finite constructions and a separate category result: a residual family of perfect rulers has $G_A$ comeager on $(0,1/2)$. The sharp gauge-size witness in assertion 2 is built explicitly by scheduling the exponents.

## Upper cover

The [square-window counting estimate](CONTINUOUS-WINDOW-MOMENT.md) bounds $\sum_{K\le n\le2K} s_n^2$ by an absolute constant for $s_n=A(2^n)/2^{n/2}$. For $\beta\in[b,1)$, $b>0$, and $2^k\le\log_2N<2^{k+1}$, the two population bounds at $N^\beta$ and $2N$ imply that all exponents giving normalized count at least $\epsilon>0$ belong to $O_b(\epsilon^{-2})$ intervals of length $O(2^{-k})$. Indeed put $m=\lceil\beta\log_2 N\rceil$, $n=\lceil\log_2N\rceil+1$. Then $|\beta-m/n|\le2/n$ and $s_m s_n\ge2^{-3/2}\epsilon$. The product of the two bounded square sums bounds the number of index pairs. A constant multiple inside the argument of $h$ changes the comparison series by at most a fixed integer shift, using monotonicity. The convergent series therefore gives zero Hausdorff measure after taking countable unions over $b,\epsilon\downarrow0$.

## A scheduled finite extension

At stages $r=2^j+k$, $0\le k<2^j$, take the midpoint exponent
$$
 \theta_r=\frac{k+1/2}{2^{j+1}}\in(0,1/2).
$$
Starting with an integer $N_0\ge3$ larger than the initial cutoff, put
$$
 N_r=N_{r-1}^{\lceil 3/\theta_r\rceil},\qquad X_r=N_r^{\theta_r}.
$$
One has $X_r\ge N_{r-1}^3$. Also $1/2-\theta_r\ge2^{-j-2}$, so $X_r/\sqrt{N_r}$ tends to zero faster than any fixed negative power of $r$. In fact $\log N_r\ge6^r\log N_0$.

There is an absolute constant $D$ with $\log\log N_r\le\log\log N_0+Dr$. To see this, sum the logarithms of the integer powers over one level. For $m=2^j$ their sum is at most
$$
 \sum_{k=0}^{m-1}\log\frac{8m}{k+1/2}
 \le m\log16 +m\log m-\log(m!)=O(m).
$$
Sum over previous levels and bound any partial current level by its full sum. Choose $C>2D+2$ and use the common witness radius $\ell_j=\exp(-C2^j)$ throughout level $j$. Then $\ell_j\log N_r=o(r^{-2})$ uniformly there. 

At each sufficiently late stage impose the following finite instructions. For any missing integer gap $r$, first insert $z,z+r$ with $z=3B+2r+1$, where $B$ is the previous frozen cutoff. The old/new cross gaps exceed the old diameter and $r$, and equality of two distinct cross gaps would require an old gap $r$. This safe pair is contained in $O(N_{r-1}+r)$ because the preceding cutoff is at most $N_{r-1}$. To cover gaps before a sufficiently late starting stage, insert their finitely many missing representations first and begin the scheduled construction at a cutoff large relative to that finite enlargement. Equivalently one may schedule gaps $1,2,\ldots$ in order starting at any stage number. All later marks lie beyond the preceding frozen cutoff.

Put $a=2^{-\theta_r}$, $\eta=1/(r+20)$, $X=X_r$, and $N=N_r$. Place a finite nearly optimal Sidon ruler in
$$
 [(a/2+\eta)X,(a-\eta)X].
$$
Here and in the next interval the cyclic CRT construction of Ruzsa supplies $(1-o(1))\sqrt{\text{length}}$ marks. For large stages the early lower endpoint exceeds its own interval diameter by more than the previous marks' maximum, because the difference is $3\eta X$ and $X\ge N_{r-1}^3$. The previous set has $O(\sqrt{N_{r-1}}+1)$ marks. Delete at most $O(N_{r-1})=o(\sqrt X)$ early upper endpoints, one per old internal gap that the early ruler uses. Cross gaps then exceed old and early internal gaps, and equality of distinct cross gaps would require a common internal gap. This gives a Sidon union. [Ruzsa's finite construction](https://doi.org/10.4064/aa-65-3-259-282).

Next put an independent near-optimal ruler in $[(1/2+\eta)N,N]$. Its least cross gap exceeds the late diameter and the old/early span since $X=o(\eta N)$. Remove at most $O(X)=o(\sqrt N)$ late endpoints to eliminate all positive gaps from the retained old/early set. Freeze the resulting Sidon set through $N$. Every fixed positive integer is eventually represented by the scheduled pairs, so the final union is perfect.

For every $\beta\in(0,1/2)$ with $|\beta-\theta_r|\le\ell_j$, $N^\beta/X=1+o(\eta)$ and $2^{-\beta}=a+o(\eta)$. Any early/late pair has $N/2<d\le N$ and $x\le(a-\eta)X<(N/2)^\beta<d^\beta$ for all sufficiently late stages. Its two blocks number $(\sqrt{a/2}-o(1))\sqrt X$ and $(1/\sqrt 2-o(1))\sqrt N$ marks. Consequently its normalized count is at least $2^{-1-\beta/2}-o(1)$ uniformly in the witness interval. Thus $G_A$ contains the limsup of the intervals centered on all the midpoints $\theta_r$ with respective level radii $\ell_j$.

## Divergence and mass transference

Assume $\sum_n h(2^{-n})=\infty$. By monotonicity this is equivalent to divergence of $\sum_n h(e^{-Cn})$ for any fixed $C>0$, and Cauchy condensation gives
$$
 \sum_{j\ge0}2^j h(\ell_j)=\infty .
$$
The intervals at level $j$ expanded to radius $h(\ell_j)$ have a full-Lebesgue-measure limsup on $(0,1/2)$. Here is an elementary check for this deterministic grid. Rescale $(0,1/2)$ to $(0,1)$ by $u=2\beta$. The expanded intervals contain the event
$$
 T_j=\{\{2^j u\}\in[1/2,1/2+c_j]\},\qquad
 c_j=\min(1/2,2^j h(\ell_j)).
$$
In particular $\sum_j c_j=\infty$. For $s<t$ the intersection has Lebesgue measure at most $c_s c_t+2^{1+s-t}c_t$. Indeed the pullback by $t-s$ doublings has density $c_t$ on every full dyadic cell of length $2^{s-t}$, and at most two partial cells intersect the first event's boundaries. Each partial cell contributes at most $2^{s-t}c_t$. Therefore the variance of $\sum_{j\le k}{\bf1}_{T_j}$ is $O(\sum_{j\le k}c_j)$. Choose a subsequence on which the latter sum first exceeds $l^2$. Chebyshev's inequality and the first Borel–Cantelli lemma give infinitely many hits almost everywhere.

The one-dimensional Mass Transference Principle of Beresnevich and Velani now gives the full $\mathcal H^h$ measure of the unexpanded limsup in every interior interval. Its hypothesis uses expanded radius $h(\ell_j)$ and the monotonicity of $h(t)/t$. The local application also follows from the whole-line statement by adding sequences of shrinking balls in the exterior of $[0,1/2]$ whose expanded limsup covers that exterior. For example exhaust the exterior by compact intervals and place fine finite grids of increasingly small balls there, with their original balls inside the exterior. This leaves the unexpanded interior limsup intact. Endpoints have Lebesgue measure zero. Divergence and monotonicity imply $h(t)/t\to\infty$ at zero, so a nonempty interval has infinite $\mathcal H^h$ measure. The deterministic ruler and unexpanded limsup were fixed before $h$ was chosen. [Beresnevich and Velani, *Annals of Mathematics* 164 (2006), Theorem 2](https://doi.org/10.4007/annals.2006.164.971).

For each fixed divergent gauge $h$, the same infinity conclusion also holds for a residual family of perfect rulers, simultaneously in every interior interval. Fix a compact interval $J\subset(0,1/2)$ with rational endpoints and a positive integer $k$. Require finitely many witness intervals of radii less than $1/k$ with horizons greater than $k$ such that their $h$-expanded intervals cover all but $2^{-k}$ of the length of $J$. On each original interval require the strict fast count at its horizon, after normalization, to exceed $2^{-1-\beta/2}-1/k$ throughout its intersection with $(0,1/2)$. Requiring actual finite marked pairs for these bounds makes the condition open in the space of Sidon sets. It is dense by the deterministic extension proved above: in any initial cylinder the tail of its witness sequence already has full expanded limsup, so a finite subfamily meets the coverage requirement. Intersect over $J,k$ and with the open dense gap-representation requirements. For each resulting perfect ruler and each such $J$, select a finite witness family for each $k$. The missing lengths are summable, so the expanded limsup has full Lebesgue measure in $J$. The original limsup is contained in $G_A$, and the local mass transference argument applies. This residual conclusion holds simultaneously for any preselected countable family of divergent gauges. In particular a residual family of perfect rulers has $G_A$ not $\sigma$-finite in $\mathcal H^{h_1}$ on every interior interval.

## Prescribing exceptional exponents

Let $h_1(t)=1/\log(1/t)$ near zero. For each Borel $E\subset(0,1/2)$ with $\sigma$-finite $\mathcal H^{h_1}$ measure, a single perfect extension in any prescribed finite prefix can satisfy $E\subseteq G_A$. It suffices first to handle sets in a fixed compact subinterval $[b,b']\subset(0,1/2)$ and then to schedule the countably many compact subintervals in the same construction as described below.

For a null set, cover it for each positive integer $l$ by open intervals of length below $e^{-l}$ with total cost at most $2^{-l}$. Combine all covers, writing $t_i=\log(1/|I_i|)$, and sort the intervals by decreasing length. The series $\sum_i 1/t_i$ converges, so $t_i/i\to\infty$ by monotonicity. Every target exponent is covered infinitely often. On a fixed compact subinterval use the same finite extension with center $\theta_i$ in the target subinterval and the fixed integer power $M>3/b$ for the successive horizons. Intervals meeting the target can be recentered on it with at most a factor two in width. Since $\log\log N_i=O(i)$, the entire interval inherits the strict count bound at its stage.

For a compact set of finite $\mathcal H^{h_1}$ measure in that fixed subinterval, split it into finitely many compact pieces of measure less than an arbitrarily small positive $c$. This follows by using small closed subintervals and the non-atomicity of the finite measure restricted to the compact set. Each piece has finite open covers with $\sum 1/t_i<2c$ and $\min t_i$ arbitrarily large: use the definition of Hausdorff measure, enlarge to open intervals, then use compactness. In a batch starting at stage $r_0$, ordering the cover gives $t_i\ge i/(2c)$. By first making $\min t_i$ large relative to $r_0$ and choosing $c<1/(16\log M)$, one gets $t_i>2(r_0+i)\log M$ throughout the batch. Thus every exponent of the piece receives a witness. Repeatedly visit each piece in finite batches. A finite Borel measure on the line is inner regular, so a Borel set of $\sigma$-finite measure splits into countably many finite-measure compact sets and a null remainder, up to containment. The null-cover stages can occupy alternate stages and the finite batches the other stages, reducing $c$ by a fixed extra factor to allow for the index change.

For clarity, the fixed-compact restriction can be removed without any uniform lower bound on the exponents. Index compact bands exhausting $(0,1/2)$ by $l$ and choose an integer power $M_l>3/b_l$ for each lower endpoint $b_l$. Divide the positive stage indices into disjoint increasing lists with positive asymptotic densities $d_l$ satisfying $\sum_l d_l\log M_l<\infty$ and with uniformly bounded weighted stage costs through each index. One explicit choice uses bands $[1/(l+5),\,1/2-1/(l+5)]$, $l\ge1$, powers $M_l=4(l+5)$, and list $l$ given by the positive integers with 2-adic valuation $l-1$. Then the cumulative cost through stage $r$ is at most $\sum_{l\le 1+\log_2 r} (r/2^l+1)\log M_l=O(r)$, and the index of the $i$-th visit to band $l$ is $O_l(i)$. At each stage use the power for its band. Thus $\log\log N_r=O(r)$ globally. Within each band's own subsequence the preceding null-cover and finite-batch argument applies with a constant depending on $l$; take its piece-mass budgets sufficiently small for that constant. The early deletion estimate remains uniform since $X_r\ge N_{r-1}^3$. The late deletion estimate uses $1/2-b'_l\gg1/(1+\log r)$ for these bands. This proves the simultaneous prescribed-set assertion.

All measure and endpoint arguments here are ordinary mathematics. A second reader checked the cover counting, growth and gap deletions, the variance calculation, mass-transference hypotheses, and the finite-batch versus null-set scheduling. The classical mass-transference theorem, the Sidon window estimate, the finite CRT construction and the published Erdős problem are credited as inputs. A source search did not establish historical priority for this endpoint-exponent classification. [Erdős 1194](https://www.erdosproblems.com/1194).
