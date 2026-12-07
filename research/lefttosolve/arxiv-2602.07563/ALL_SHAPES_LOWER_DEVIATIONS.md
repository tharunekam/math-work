# The lower-deviation rate for every limiting rectangular shape

Fix finite $\alpha,\beta\ge1$, take $m/k\to\alpha,\ n/k\to\beta$, and write $C=C_{k,m,n}$ for the physical unscaled minimum cost. Let $L(a)=\lim k^{-1}\log\mathbb E e^{-akC}$ for $a\ge0$, whose existence, including at $(1,1)$, is proved in [the saturated free-energy proof](SATURATED_NEGATIVE_PHYSICAL_FREE_ENERGY.md). Then $L$ is continuously differentiable at all $a>0$ with locally Lipschitz derivative. Its derivative is strictly increasing, and $-L'(a)$ decreases continuously from the limiting ordinary mean $M$ to zero. For every $0<d<M$,
\[
 \lim_{k\to\infty}\frac1k\log\mathbb P(C\le d)=-I(d),\qquad
 I(d)=\sup_{a\ge0}\{-ad-L(a)\}.
\]
The supremum is attained at the unique $a$ with $-L'(a)=d$. The same tilted argument gives the usual local rate for intervals about $d$. Below, the finite physical comparison at large negative marks additionally gives the small-cost asymptotics
\[
 I(d)=-\log d-H(\alpha)-H(\beta)+O_{\alpha,\beta}(d\log(1/d)),\qquad
 H(r)=r\log r-(r-1)\log(r-1).
\]
Here $H(1)=0$. These are real large-deviation and pressure regularity conclusions for the original physical costs.

## Regularity and the exposed costs

Set $L_k(a)=k^{-1}\log \mathbb E e^{-ak C}$. The [optimal-cone inequality](ALL_RECTANGLE_OPTIMAL_CONE_VARIANCE_TUBE.md) gives, for $a>0$,
\[
 0\le L_k''(a)=k\operatorname{Var}_{-ak} C\le k^2/(1+ak)^2\le 1/a^2,\qquad
 -L_k'(a)=\mathbb E_{-ak}C\le k/(1+ak).
\]
The derivative bounds and compact-interval equicontinuity, together with real convergence of $L_k$, imply $L_k'\to L'$ locally uniformly on $(0,\infty)$. Indeed any uniformly convergent subsequence of derivatives integrates to the same limiting differences of $L$, so every subsequential derivative limit is the same. This gives $C^{1,1}$ locally, with the stated local upper curvature, and $-L'(a)\to0$ as $a\to\infty$.

For a compact interval $a\in[0,A]$ the [conditional path argument](UNIFORM_RECTANGULAR_NORMAL_APPROXIMATION.md) supplies a positive lower bound for $-L_k'(a)$ if $m/k,n/k$ stay bounded. In detail $Y=(mn/k)C$ receives normalized tilt $-ak^2/(mn)\in[-A,0]$. Its untilted mean is at most $2k$, and it dominates half a gamma variable of shape $\lceil k/2\rceil$ and rate one. For $t=2(\exp(4A+2)-1)$, the same real difference quotient as in the normal-approximation proof gives $\mathbb E_{-ak}Y\ge k/t$. Hence $\mathbb E_{-ak}C$ is bounded below by a positive constant on every such compact aspect and mark set. The path inequality also gives $L_k''(a)\ge(\mathbb E_{-ak}C)^2/2$. Integration proves strict increase of the limiting derivative with a positive lower slope on compact intervals.

At zero, choose one integer sequence representing the given limiting pair. If at least one ratio exceeds one, take rounded dimensions, for which the [finite-horizon origin theorem](FINITE_HORIZON_INVERSE_LOG_DISK.md) supplies a common positive-radius disk. For $(1,1)$ use the exact square sequence, with its [fixed disk](FIXED_SATURATED_ORIGIN_DISKS.md). In the $a$ coordinate these give a common complex disk about zero, after a constant rescaling. The path majorant $\mathbb E e^{uY}\le (1-u)^{-2k}$ for real $u<1$ with $u\ge0$, followed by the Carathéodory bound as in the normal-approximation proof, shows that the normalized analytic logarithms form a locally bounded family on a smaller disk. Real convergence on the positive radius and the identity theorem give a common analytic limit there, by Montel's theorem. In particular $-L'(0)=M$ exists and equals the limit of the exact mean on this representative sequence. All integer sequences approaching the same ratios give the same limiting mean: this also follows by monotone subboard squeezing of the exact Coppersmith–Sorkin mean formula. Explicitly its limiting double integral is
\[
 M=\int_{s,t\ge0,\ s+t<1}\frac{ds\,dt}{(\alpha-s)(\beta-t)}.
\]
For a justification through either saturated corner, first truncate the triangle away from $s=1,t=1$. The contribution of the last $\epsilon k$ rows of the sum in $i$ is at most $\epsilon/(1-\epsilon)+O(1/k)$ uniformly for $\alpha,\beta\ge1$: for $i\ge(1-\epsilon)k$ there are $k-i$ choices of $j$ with $n-j\ge(1-\epsilon)k$, and $m-i\ge k-i$. The same argument controls the last columns. Apply the corresponding integrable corner bound to the limit. This gives $M=\zeta(2)$ on the square.

For the probability upper bound use the Laplace transform at any $a>0$. For the lower bound, choose $d'<d$ and tilt at the unique $a'$ exposing $d'$. Under this tilt the exact mean converges to $d'$ and the variance is at most $1/[k(a')^2]$. Therefore any fixed small interval around $d'$ has tilted probability tending to one. Reversing the exponential tilt on that interval gives the local lower exponent $a'd'+L(a')$ after shrinking the interval. Letting $d'\uparrow d$ proves the tail statement, using continuity of the inverse slope and of $L$. The same argument applies to a specified neighborhood of an exposed $d$.

## Exact finite comparison at very negative marks

Let $N=\binom mk\binom nk k!$, the number of size-$k$ matchings. For any $t>0$,
\[
 N(1+t)^{-k}\prod_{j=1}^k\frac{j}{j+(mn-k)/(1+t)}
 \ \le\ \mathbb E e^{-tC}\ \le\ N(1+t)^{-k}.
\]
For the upper bound the maximum of $N$ nonnegative matching weights is bounded by their sum. For the lower bound count only the event that the globally $k$ lightest edges form a matching. For any fixed matching the complement of these edges must exceed the maximum of the selected entries. Conditional on their values, this has probability $e^{-(mn-k)\max_i y_i}$. After multiplication by $e^{-t\sum y_i}$ and integration, the selected variables become independent exponentials of rate $1+t$, with normalization $(1+t)^{-k}$. The maximum has independent order spacings of rates $(1+t)j$, $1\le j\le k$. Different matchings give disjoint events almost surely, proving the inequalities.

Taking $t=ak$ gives
\[
 0\le H(\alpha)+H(\beta)-1-\log a-L(a)
 \le H(1+\alpha\beta/a).
\]
Indeed $\log(k!)/k=\log k-1+o(1)$; the log product per $k$ tends to $\int_0^1\log[x/(x+\alpha\beta/a)]dx=-H(1+\alpha\beta/a)$. This follows also directly by the gamma product or by truncating the integrable log singularity at zero.

It remains to bound the cost of taking the Legendre transform of the error. Taking $a=1/d$ in the upper estimate for $L$ gives $I(d)\ge-\log d-H(\alpha)-H(\beta)$. For the reverse bound put $q=ad$ at the maximizing $a=a(d)$. As $d\downarrow0$, $a(d)\to\infty$. The lower estimate for $L$ and the just-proved lower bound for $I$ imply
\[
 q-1-\log q\le H(1+\alpha\beta/a(d))=o(1).
\]
Hence $q\to1$, so $1/a(d)=O(d)$. Another use of the lower bound on $L$ and $1+\log q-q\le0$ bounds the excess of $I(d)$ over $-\log d-H(\alpha)-H(\beta)$ by $H(1+O(d))=O(d\log(1/d))$. This establishes the stated deep lower-tail formula without extrapolating the complex zero-free region.
