# A certified Lyapunov exponent for the original modular growth prefix

The normal form identifies a projective modular word, up to a bounded change of its two ends, with a positive word alternating runs of the two shears. For run lengths $k_1,\ldots,k_t\ge1$ the resulting operator norm is that of a product of $C_k=\left(\begin{smallmatrix}k&1\\1&0\end{smallmatrix}\right)$, up to bounded end factors. Its signed word length differs by a bounded constant from $L=\sum_i(k_i+1)$. Use the all-prefix collision estimate for this normal form. The coordinate restriction to the original marked congruence group is essential in that estimate.

Let $\phi=(1+\sqrt5)/2$ and $q=1/\phi$. The probabilities $p_k=\phi^{-k-1}$ sum to one, $P(K>m)=q^m$, and $E(K+1)=D=3+q$. A specified string of runs has probability exactly $\phi^{-L}$. Define
\[
 f_k(x)=\frac{1}{k+x},\qquad
 X=[0;K_1,K_2,\ldots],\qquad
 \gamma=E\log(K+X),\qquad \mu=\gamma/D,
\]
where $K$ and all $K_i$ are independent with this law. Every $f_k$ takes $[0,1]$ into itself. The derivative of a composition of two of these maps has absolute value at most $1/4$. Consequently the infinite continued fraction exists for every input sequence, uniformly in its tail. Its law is stationary, since $f_K(X)$ has the same distribution as $X$.

## Exponential count of word prefixes having excess norm

The action of $C_k$ on the positive vector $(1,x)$ is $(k+x)(1,f_k(x))$. For a product $P=C_{K_m}\cdots C_{K_1}$ the two entries in its first column dominate the corresponding entries in the second, and the upper entry of its first column dominates its lower entry. Hence $\log\|P\|_2$ differs from the logarithm of its upper-left entry by a number in $[0,\log2]$. The latter logarithm is precisely $\sum_i\log(K_i+X_{i-1})$, where $X_0=0$ and $X_i=f_{K_i}(X_{i-1})$. Coupling with a stationary initial state and using the one-Lipschitz property of $\log(k+x)$ on this interval gives
\[
 E\log\|P\|_2 \le m\gamma+\log 2+\sum_{i\ge0}4^{-\lfloor i/2\rfloor}
 =m\gamma+\log 2+8/3 .
\]

For any $\nu>\mu$, choose $m$ large enough that $E(\log\|P\|_2-\nu L)<0$ on an $m$-run block. These quantities admit an exponential moment about zero: the run law has an exponential tail, and each individual norm is at most $k+1$. There are $s,\eta>0$ such that
\[
 E\big[\|P\|_2^s e^{(-s\nu+\eta)L}\big]<1 .
\]
This follows by first differentiating in $s$ at the origin with $\eta=0$, then by continuity in $\eta$. Split an arbitrary string into complete $m$-run blocks plus a remainder of fewer than $m$ runs. Submultiplicativity and the geometric series in the number of complete blocks show that
\[
 \sum_{\text{all run strings}}\phi^{-L}e^{\eta L}
      (\|P\|_2e^{-\nu L})^s<\infty .
\]
In particular strings of cost $L$ and norm greater than $e^{\nu L}$ have cardinality $O((\phi e^{-\eta})^L)$. Bounded normal-form end corrections can be absorbed by applying the estimate with $\mu<\nu'<\nu$. Among group elements of length at most $r$, prefixes of length $m\ge\varepsilon r$ violating this bound account for $o(\phi^r)$ elements: split at that prefix and use the $O(\phi^{r-m})$ bound for the remaining suffix, then sum geometrically. This allows using $\mu+\varepsilon$ in the all-prefix congruence count.

Specifically that count bounds the number of remaining collisions in a radius-$r$ ball by
\[
 C_\varepsilon \phi^r n^{-3}
 \exp\big((4\mu-\log\phi+O(\varepsilon))r\big).
\]
Its inputs are the projective hyperbolic midpoint intersection bound, the trace and divisor bound for congruence kernel matrices, and the prefix factorization of a kernel element into two prefixes whose total length is at most its length plus a uniform error. Thus for every $c<3/(4\mu-\log\phi)$ the true consecutive **signed** spheres are strictly increasing throughout $r\le c\log n$ for all sufficiently large $n$. Fixed small radii are governed by the integral injectivity calculation. This concerns the adjacent radii in the original question. The full all-radius assertion still requires control of the intervening and descending spheres.

## Exact numerical bounds

The accompanying Python certificate uses rational and integer arithmetic only. It computes upper and lower distributions at an even depth of 16 independent inverse maps, retaining $K\le44$. It starts from the endpoints 1 and 0 respectively, bracketing every possible continued-fraction tail. Because $f_k$ is decreasing it alternates the rounding direction at successive steps on a grid of 8192 intervals. Thus the upper terminal state for each retained string bounds its stationary state above; the lower terminal state bounds it below. It independently rounds every probability mass outwards at scale $10^{24}$.

A string with an omitted earlier run has probability at most $16q^{44}$; its terminal logarithm is bounded by $K+1$, independent of these earlier runs. The omitted final-run expectation is at most $q^{44}(44+D)$ by the memoryless geometric distribution. To evaluate logarithms, the program divides its rational argument by a power of two until it is between one and two, sets $z=(x-1)/(x+1)\le1/3$, and bounds the rest of the 16-term positive series for $2\operatorname{arctanh}z$ by $2(1/3)^{33}/(33(1-1/9))$. All decimal endpoints below are rounded outwards.

| Quantity | Certified lower bound | Certified upper bound |
|---|---:|---:|
| Per-run exponent $\gamma$ | 0.943586768 | 0.943657921 |
| Per-letter exponent $\mu$ | 0.260800968 | 0.260820635 |
| Consecutive-growth constant $3/(4\mu-\log\phi)$ | 5.337406719 | 5.338153814 |

In particular the concrete choice $c=5.3374$ is valid. The direct single-run operator norm bound gives only $\mu\le0.268195743$, since mismatched successive positive runs do not maximize each other's singular directions.

[Integer certificate](https://github.com/tharunekam/math-work/blob/627c5ed45d229d2010d3b0dca86479355423a722/research/math-fleet/workers/w248/geometry/lyapunov_certificate.py) · [Exact output](https://github.com/tharunekam/math-work/blob/cc3357f7442dd7f88ce505ad4551c2bdb141dffc/research/math-fleet/workers/w248/receipts/lyapunov-certificate.json)
