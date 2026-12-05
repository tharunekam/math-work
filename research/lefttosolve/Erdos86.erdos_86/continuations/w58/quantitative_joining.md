# Small correlations bound the density even for a singular joining

Assume the commuting square-free edge events and rectangle limits $\eta\le\lambda$ of the other joining notes. Write $p_i=\mu(X_i)\to p$, $f_i=1_{X_i}\rightharpoonup f$ in $L^2$, and write $T$ for the Markov operator of the unweighted limiting joining $\lambda$. The two marginal densities of $\eta$ equal $f$. The ordinary square inequality at a fixed coordinate $k$ gives

$$
2\int f_k(x)f_k(y)\,d\eta(x,y)
\le\int f_k(x)f_k(y)\,d\lambda(x,y).
$$

Indeed $X_k\cap R_iX_k$ is $R_k$-invariant, and $f_i+R_k f_i\le1$ there for $i\ne k$. Integrating and sending $i$ to infinity tests only the fixed rectangle $X_k\times X_k$.

**Theorem.** If $\langle h,Th\rangle\le\theta\lVert h\rVert_2^2$ for all mean-zero $h$ and some $\theta\in[0,1]$, then

$$
p(2p-1)\le\theta(1-p)+\sqrt{\theta(1-p)}.
$$

Alternatively, if $\epsilon=\sup_{A,B}|\lambda(A\times B)-\mu(A)\mu(B)|$, then $2p^3\le p^2+\epsilon+4\sqrt\epsilon$. The test sets are arbitrary measurable events. These estimates allow singular $\lambda$.

Put $u_k=f_k-f$ and $v=f(1-f)$. We have $u_k\rightharpoonup0$ and $u_k^2=(1-2f)f_k+f^2\rightharpoonup v$. Choose successively longer blocks of indices going to infinity such that for distinct $k,l$ in a block of length $L$,

$$
|\langle u_k,u_l\rangle|\le1/L,\qquad
|\langle u_k^2,u_l^2\rangle-\lVert v\rVert_2^2|\le2/L.
$$

For the latter requirement first choose indices with $|\langle u_k^2-v,v\rangle|\le1/L$. When adding $l$ to a partially chosen block, test the weak limits against the finitely many $u_k,u_k^2$. Let $M=L^{-1}\sum_{k}u_k\otimes u_k$ in each block. For $q_{kl}=u_ku_l$, expansion gives

$$
\int M^2\,d\lambda=L^{-2}\sum_{k,l}\langle q_{kl},Tq_{kl}\rangle.
$$

In the spectral case each summand is at most $(\int q_{kl})^2+\theta\int q_{kl}^2$. The diagonal terms are bounded and have proportion $1/L$. Hence $\limsup_L\int M^2\,d\lambda\le\theta\int v^2$. Using $0\le v\le1/4$ and $\int v\le p(1-p)$ gives $\int v^2\le p(1-p)/4$. Cauchy–Schwarz and $\eta\le\lambda$ bound $|\int M\,d\eta|$ by $\sqrt{p\int M^2\,d\lambda}$.

In the rectangle-discrepancy case, every $q_{kl}$ lies in $[-1,1]$. Writing its positive and negative parts as integrals of level sets gives

$$
|\langle q_{kl},Tq_{kl}\rangle-(\int q_{kl})^2|\le4\epsilon.
$$

Thus $\limsup_L|\int M\,d\eta|\le2\sqrt{\epsilon}$. 

In the expansion of $\int f_k\otimes f_k\,d\eta$, the two terms involving one $u_k$ and one $f$ tend to zero: integrating out the other coordinate produces a fixed bounded test, by marginal domination. The remaining fixed term satisfies $\int f(x)f(y)\,d\eta\ge p^3$. For $p>0$ this follows by considering $\eta/p$ as a probability with two marginal densities $f/p$. Cauchy–Schwarz gives $\mathbb E[(f(x)f(y))^{-1/2}]\le1/p$, using only the positive support. Jensen's inequality then gives $\mathbb E[f(x)f(y)]\ge p^2$.

Averaging the square inequality over the chosen blocks proves the claims. In the spectral case the right side is at most $p_k^2+\theta p_k(1-p_k)$, while the limiting lower bound for its left side is $2p^3-p\sqrt{\theta(1-p)}$. In the rectangle-discrepancy case the right side is at most $p_k^2+\epsilon$ and the lower bound on the left is $2p^3-4\sqrt{\epsilon}$. The case $p=0$ is immediate.
