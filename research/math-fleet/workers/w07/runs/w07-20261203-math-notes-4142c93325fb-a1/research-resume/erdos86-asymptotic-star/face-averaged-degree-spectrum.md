# Where degree variance can occur in asymptotically extremal cube subgraphs

Let $p_m$ be the maximum edge density of a square-free subgraph of $Q_m$. For an actual square-free $G\subset Q_n$, let $f_i(x)$ be the indicator of its incident $i$-edge, $g(x)=n^{-1}\sum_i f_i(x)$ its normalized degree, and $p=\mathbb E g$. Expectations are for uniform $x$. Write $\widehat g(S)$ for the Walsh coefficient for $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$. The following restriction uses all dimensions of actual cube faces and does not require star optimality.

For $1\le m\le n$, define $\lambda_{n,m}(s)=\binom{n-1-s}{m-1}/\binom{n-1}{m-1}$ for $s\le n-1$, treating an impossible choice as zero. Then

$$\sum_{\varnothing\ne S\subsetneq[n]}\lambda_{n,m}(|S|)^2\widehat g(S)^2\le p(p_m-p). \tag{1}$$

For any $0<\delta<1$, there is also a top-level estimate

$$\sum_{|S|\ge(1-\delta)n}\widehat g(S)^2\le\delta/4. \tag{2}$$

**Proof of (1).** For a uniformly chosen $m$-subset $R$ of axes let $Z_R(x)$ be the density of $G$ on the $R$-face through $x$. It equals $m^{-1}\sum_{i\in R}\mathbb E_{x_R} f_i(x)$, where the average resamples the bits indexed by $R$ and keeps all other bits fixed. Every face density belongs to $[0,p_m]$ and $\mathbb E_{R,x}Z_R(x)=p$. Hence $\operatorname{Var}_{R,x}Z_R(x)\le p(p_m-p)$, and this also bounds $\operatorname{Var}_x\mathbb E_R Z_R(x)$.

Since $f_i(x)=f_i(x^i)$, its $S$-coefficient vanishes whenever $i\in S$. For each $i\notin S$ the term $\widehat f_i(S)$ in $Z_R$ survives exactly when $i\in R$ and $R\cap S=\varnothing$. The probability of these two events is $(m/n)\lambda_{n,m}(|S|)$. Thus the $S$-coefficient of $\mathbb E_R Z_R(x)$ equals $\lambda_{n,m}(|S|)\widehat g(S)$. The full-set coefficient of $g$ vanishes. Parseval gives (1).

**Proof of (2).** For nonempty $S$, Cauchy–Schwarz yields

$$\widehat g(S)^2\le\frac{n-|S|}{n^2}\sum_{i\notin S}\widehat f_i(S)^2.$$

For the indicated sets the coefficient factor is at most $\delta/n$. For each $i$, its total nonconstant Fourier energy is the variance of an indicator, at most $1/4$. Summing proves (2).

**Asymptotically maximal graphs.** Face averaging makes $p_n$ nonincreasing, so $p_\infty=\lim_{n\to\infty}p_n$ exists. For any sequence of square-free graphs of densities $p=p(n)\to p_\infty$, (1) implies

$$\lim_{\delta\downarrow0}\limsup_{n\to\infty}\sum_{1\le|S|\le\delta n}\widehat g(S)^2=0.$$

Indeed, for fixed $m$ and $0<\delta<1$, the smallest multiplier on these levels tends to $(1-\delta)^{m-1}$. The limsup of this partial energy is therefore at most $p_\infty(p_m-p_\infty)/(1-\delta)^{2m-2}$. First take $\delta\downarrow0$, then $m\to\infty$. With (2), this shows that whenever normalized degree variance stays bounded below on a subsequence, a positive amount must remain at levels between $\delta n$ and $(1-\delta)n$ for some fixed $\delta>0$ along that subsequence.

In geometric terms, on any such subsequence a positive fraction of adjacent cube-vertex pairs have degrees differing by a positive constant times $n$. The same holds for a positive fraction of distance-two pairs, whose vertices lie on the same side of the cube bipartition. For independent uniform $x$ and a uniformly sampled axis or ordered pair of distinct axes, Parseval gives

$$\mathbb E(g(x)-g(x^i))^2=\frac4n\sum_S |S|\widehat g(S)^2,$$

$$\mathbb E(g(x)-g(x^{ij}))^2=\frac8{n(n-1)}\sum_S |S|(n-|S|)\widehat g(S)^2.$$

Each expectation is bounded below by the corresponding minimum weight on the interior band times its positive energy. Each squared difference is at most one, giving the stated positive-fraction interpretation. The adjacent pairs here range over the edges of the ambient cube; this conclusion does not identify which such edges belong to $G$.

**Unresolved terms.** The inequalities do not control the variance on that middle range. They also do not constrain the constant term $p(p-1/2)$ in the proposed normalized excess $\mathbb E[g(g-1/2)]=\operatorname{Var}(g)+p(p-1/2)$. An asymptotically regular sequence with hypothetical density $p_\infty>1/2$ satisfies the variance conclusions. A proof of the original conjecture must address this possibility even if the nonconstant spectrum is completely controlled.
