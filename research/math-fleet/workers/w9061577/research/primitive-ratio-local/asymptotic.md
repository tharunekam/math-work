# Asymptotic separation of the two local conditions

This counts primitive odd directions $(u,v)$ with $u\le v$ and $u+v\le X$. Each direction is counted once. Let $I(X)$ count directions admitting integral local points at every prime, and let $Q(X)$ count directions admitting projective rational local points at every completion. The local classification in `README.md` gives

$$\lim_{X\to\infty}\frac{Q(X)}{I(X)}=K
=\prod_{p\in\mathcal I}\left(1+\frac{1}{p(p^2+p+1)}\right).$$

Consequently the limiting proportion of rational-locally-soluble directions that fail some integral local condition lies between $0.0103577817878712$ and $0.0103577817883661$.

For an even sum $s>2$, exactly $\varphi(s)/2$ primitive odd ordered directions have $u+v=s$. Indeed coprimality is equivalent to $\gcd(u,s)=1$, all such $u$ are odd, and $u\leftrightarrow s-u$ has no fixed point. The exception $s=2$ contributes one direction. Let $\rho$ be the completely multiplicative indicator of freedom from primes in $\mathcal I$. Its counting function satisfies $A(x)=\sum_{m\le x}\rho(m)\sim c x(\log x)^{-1/3}$, with $c>0$, by the Frobenian multiplicative-function theorem applied in the companion note.

By Möbius inversion,
$$\sum_{m\le x}\rho(m)\frac{\varphi(m)}{m}
=\sum_{d\le x}\frac{\mu(d)\rho(d)}d A(x/d)
\sim c' x(\log x)^{-1/3},\quad
c'=c\prod_{p\notin\mathcal I}(1-p^{-2}).$$
For $d\le\sqrt x$ the normalized summands are bounded by a constant times $d^{-2}$; the remaining tail contributes $O(\sqrt x)$ before normalization. Partial summation gives total weighted mass $\sum_{m\le x}\rho(m)\varphi(m)\sim (c'/2)x^2(\log x)^{-1/3}$. Removing the Euler factor at 2 and reinstating only its positive powers gives the even proportion
$$\frac{\sum_{k\ge1}\varphi(2^k)/2^{2k}}{\sum_{k\ge0}\varphi(2^k)/2^{2k}}=\frac13.$$
For example this step follows by first replacing $\rho$ by its odd-support restriction in the same Frobenian and Möbius argument, then summing the dyadic decomposition with an absolutely convergent tail. Thus $I(X)\sim(c'/12)X^2(\log X)^{-1/3}$.

Every positive even rational-locally-soluble sum has a unique decomposition $s=d^3m$ where all factors of $d$ are inert and $m$ is even and free of inert primes. Here $\varphi(s)=\varphi(d^3)\varphi(m)$. Substitution gives the limiting ratio as $\sum_d\varphi(d^3)/d^6$, over integers supported on inert primes. Dominated convergence uses the $O(d^{-3})$ summands for $d\le X^{1/6}$. For the remaining range, the trivial weight bound gives $O(X^2\sum_{d>X^{1/6}}d^{-3})=O(X^{5/3})$. The isolated $s=2$ adjustment in the count contributes $O(X^{4/3})$ at most after summing $\varphi(d^3)$ for $d\le X^{1/3}$. Multiplication over primes yields the displayed factor, since $\sum_{k\ge1}\varphi(p^{3k})/p^{6k}=1/[p(p^2+p+1)]$.

The code classifies all 26,174 inert primes through one million exactly. It multiplies each rational factor with outward rounding at 30 decimal places. The omitted logarithmic tail is less than $\sum_{n>10^6}n^{-3}<1/(2\cdot10^{12})$. For $0\le t<1$, $e^t\le1/(1-t)$ gives the rigorous product upper endpoint. Run `node local-constant.mjs` to reproduce `constant.json`. This proportion concerns local solubility of directions and does not estimate the count of global representations.
