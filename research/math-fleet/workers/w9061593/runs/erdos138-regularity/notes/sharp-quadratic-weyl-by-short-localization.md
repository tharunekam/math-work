# A short-interval amplification for a large quadratic Weyl sum

Let $0<\delta\le1$, $\delta^6N\ge2^{19}$, and suppose
$$\left|\sum_{j=0}^{N-1}e(\theta j^2+bj+c)\right|\ge\delta N,$$
where $e(t)=\exp(2\pi it)$. There are integers $1\le q\le80\delta^{-2}$ and $z$ for which
$$\delta^8N^2\,|q\theta-z|\le2^{23}.$$

1. Expand the squared sum into its diagonal and the real parts of the original positive-shift overlaps. Each overlap at $h$ has norm at most $N-h$. The shifts with norm at least $\delta^2N/8$ form a set $S$ of at least $\delta^2N/4$ distinct integers in $[1,N)$. For each such $h$, the complex overlap is a unit scalar times a geometric sum of frequency $2h\theta$. Writing $\|x\|$ for the distance to the nearest integer, the geometric-sum bound gives $\|2h\theta\|\le4/(\delta^2N)$. The same conclusion holds immediately at integral frequencies.
2. Set $L=\lfloor\delta^2N/128\rfloor$. The size assumption gives $\delta^2N/256\le L\le\delta^2N/128$ and $1\le L\le N$. Partition $[0,N)$ into at most $2N/L$ consecutive intervals of length at most $L$. One contains at least $\delta^2L/8$ actual elements of $S$. Subtract its smallest hit from every hit in that interval. The resulting set $R\subset[0,L)$ has density at least $\sigma=\delta^2/8$, and every $r\in R$ satisfies $\|2r\theta\|\le\varepsilon=8/(\delta^2N)$.
3. Apply the original hit-pair amplification at worker commit 89d0cbc0. The two numerical hypotheses are $\sigma^2L\ge\delta^6N/16384\ge20$ and $2L\varepsilon\le1/8$. It supplies $1\le t\le5/\sigma$ with $\sigma^2 L\|t(2\theta)\|\le40\varepsilon$. Set $q=2t$. Then $q\delta^2\le80$ and $\delta^8N^2\|q\theta\|\le40\cdot8\cdot16384=5242880<2^{23}$.

For the hit-pair amplification, a collision in ordinary blocks gives a short separation $t$. A collision modulo $tK$ yields a second pair of genuine hits whose separation is $kt$ for $k\ge K$. The short residual multiplied by $k$ stays within one half of zero, so its error is at most $2\varepsilon/k$. The argument applies on every translated interval and is uniform in the original linear and constant coefficients.

The exact overlap identity and dense proper-shift extraction have Lean source at e40e50be. The pair and varying-denominator arguments have source at 89d0cbc0 and their exact-source checker is run 48036018435. A native check of the combined Lean result is still pending.
