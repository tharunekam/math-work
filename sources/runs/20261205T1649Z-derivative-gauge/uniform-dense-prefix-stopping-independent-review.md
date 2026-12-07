# Independent review of the dense-prefix stopping bound

The stopping argument proves the uniform lemma in `uniform-dense-prefix.md`. For independent valuations with $\Pr(V_p=j)=(1-1/p)p^{-j}$, $q,X\ge2$, $C>0$ and fixed $k\ge0$, its bound is
\[
 \Pr(\text{a dense prefix reaches }X)\ll_k
 \min\{1,(\log(2q)+\log^+ C)/\log X\}.
\]
Set $t=q\max(1,C)$, $T=\log(2t)>1$, and $\theta(d)=td(T+\log d)^k$. This enlarges every allowed threshold $Cqd(\log(2qd))^k$ and absorbs the entire dependence on $C$ into $T$.

**Prime filtration.** Write $p_i$ for the $i$th prime and $D_i=\prod_{j\le i}p_j^{V_{p_j}}$, with $D_0=1$. Put $A(y)=\sum_{p\le y}\log p/(p-1)$ and $M_i=\log D_i-A(p_i)$, with $M_0=0$. Since $\mathbb E V_p=1/(p-1)$, this is an integrable martingale. At index $i$ first stop successfully if $D_i\ge X$. Otherwise stop in failure if $p_{i+1}>\theta(D_i)$, and reveal $V_{p_{i+1}}$ only when the test permits. This condition is measurable at index $i$. Equality at the cutoff permits the prime. On failure all primes through $\theta(D_i)$ have been tested and $A(\theta(D_i))=A(p_i)$ (both sums are zero when $i=0$). The stopping index is bounded by $\pi(\theta(X))$ because each reveal takes place from some $D_i<X$. The geometric overshoot is integrable without a bound on its size. Bounded optional stopping yields $\mathbb E M_{\tau}=0$.

Only the one-sided inequality $A(y)\le\log y+B$ for $y\ge 2$ is required. Indeed $\vartheta(n)=\sum_{p\le n}\log p\ll n$ follows by telescoping $\vartheta(2m)-\vartheta(m)\le\log\binom{2m}{m}\le2m\log2$ at powers of two. Then $\log(n!)\ge\sum_{p\le n}\lfloor n/p\rfloor\log p\ge n\sum_{p\le n}\log p/p-\vartheta(n)$, while $\log(n!)\le n\log n$. Passing from $1/p$ to $1/(p-1)$ adds a bounded sum, since $\sum_{n\ge2}\log n/[n(n-1)]<\infty$. Take $n=\lfloor y\rfloor$.

**Bounds at stopping.** Write $u=\log X$ and $F$ for failure. On $F$, the final product $d<X$ gives
\[
 M_\tau\ge -T-k\log(T+\log d)-B.
\]
On success, let $d<X$ be the preceding product, $s=\log d$, and $p$ the crossing prime. The new product is $dp^v\ge X$ with $v\ge1$. Hence $M_\tau\ge\max\{s,u-\log p\}-B$. Since $\log p\le s+T+k\log(T+u)$,
\[
 M_\tau\ge [u-T-k\log(T+u)]/2-B.
\]
There is a constant $K_k$ for which this is at least $u/4$ whenever $u\ge K_k T$. Optional stopping and $d<X$ on $F$ then give $P(u)\ll_k (T+\log(T+u)+1)/u$, where $P(u)$ is the probability of reaching $e^u$. The bound $P(u)\le1$ extends the resulting minimum bound to all $u>0$ upon enlarging the constant. The same process and filtration apply to all thresholds $X=e^u>1$.

**Removing the extra logarithm.** Couple all levels by the same prime valuations. If a run fails at $d$ before reaching $X$, it reached each lower level $e^v<d$ by a valid prefix. The layer-cake formula therefore gives
\[
 \mathbb E[\mathbf1_F\log(T+\log d)]
 \le \log T+\int_0^\infty\frac{P(v)}{T+v}\,dv
 \le \log T+O_k(1).
\]
The integral over $[0,T]$ is at most $\log 2$. Over $[T,\infty)$ use the crude bound and $T+v\le2v$. The remaining integrals are bounded by a constant times $\int_T^\infty [T+1+\log(2v)]v^{-2}dv=1+(2+\log(2T))/T$. The expected negative contribution on failure is thus at most $O_k(T)$. A second application of the stopping identity gives $P(u)\ll_k T/u$ for $u\ge K_kT$, while $P(u)\le1$ suffices for smaller $u$.

This establishes the full geometric-valuation probability estimate with constants uniform in $q,C,X$. The optional-stopping argument applies directly to a fresh full prime sequence. A continuation beyond a stopped prime uses the independent-tail enlargement in the original lemma.
