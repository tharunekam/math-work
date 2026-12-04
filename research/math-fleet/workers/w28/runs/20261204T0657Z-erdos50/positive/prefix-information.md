# Information carried by the early Euler factors

Assume the actual totient-ratio law has an ordinary derivative $0<F'(x)<\infty$ at an interior point. Write $A_Z=\{|X-x|\le Z^{-1}\}$, $Q_Z=\mathbb P(\cdot\mid A_Z)$, $R_P=\prod_{p\le P}(1-1/p)^{B_p}$, and $\mathcal B_P=\sigma(B_p:p\le P)$. Fix $30/43<\alpha<1$ and put $P=Z^\alpha$. Then
$$
\liminf_{Z\to\infty}\frac{D_{\rm KL}(Q_Z|_{\mathcal B_P}\;\|\;\mathbb P|_{\mathcal B_P})}{\log Z}
\ \ge\ \alpha+\alpha\log(1/\alpha).
$$

For each fixed $u\in[\alpha,1]$, let $C_u=\{|R_P-x|\le 2Z^{-u}\}$. The [terminal Poisson law](../negative/conditional-terminal-primes.md) gives conditional probability tending to $\alpha/u$ for no marked prime in $(P,Z^u]$. On this event $R_P=R_{Z^u}$ exactly. The [local tail estimate](../negative/local-tail-depletion.md) gives $Z^u(R_{Z^u}-X)\to0$ in $Q_Z$-probability, including $u=1$. As $|X-x|\le Z^{-1}$, it follows that $\liminf Q_Z(C_u)\ge\alpha/u$. At $u=\alpha$ the prime interval is empty and the same conclusion gives convergence to one.

In the unconditional product measure $\mathbb P(C_u)\ll Z^{-u}$. To see this, put $V=Z^u(\log Z)^2$. The probability of no marks in $(P,V]$ tends to $\alpha/u$ by Mertens' product theorem. Independently, $\sum_{p>V}B_p/p\le Z^{-u}$ with probability tending to one by Markov's inequality and $\sum_{n>V}n^{-2}=O(V^{-1})$. Both tail events are independent of $C_u$. Their intersection with $C_u$ implies $|X-x|\le3Z^{-u}$. The finite upper density at $x$ gives the claim.

Choose a fixed partition $\alpha=u_0<\cdots<u_k=1$. The events $C_{u_i}$ decrease with $i$. Partition the prefix space into the complement of $C_\alpha$, $C_{u_i}\setminus C_{u_{i+1}}$ and $C_1$. The unconditional mass of any cell inside $C_{u_i}$ is at most $O(Z^{-u_i})$. The data-processing inequality and the entropy bound $\log(k+2)$ for this finite partition give
$$
\frac{D_{\rm KL}}{\log Z}\ge\alpha Q_Z(C_\alpha)
+\sum_{i=1}^k (u_i-u_{i-1})Q_Z(C_{u_i})-o(1).
$$
Take the lower limit for each fixed partition, then refine the partition. The integral of $\alpha/u$ on $[\alpha,1]$ gives the stated bound.

For comparison the full information budget $D_{\rm KL}(Q_Z\|\mathbb P)=-\log\mathbb P(A_Z)=\log Z+O(1)$. Since $\alpha+\alpha\log(1/\alpha)<1$, the prefix bound respects this budget at every fixed cutoff. The marginal divergence of a specified rare conditioning event need not be bounded by the unconditional Shannon entropy of that marginal. This result places a price on conditioning at a fixed point but gives no contradiction.
