# The spectrum of vertex degrees near the maximum edge density

Let $G$ be a square-free subgraph of $Q_n$, $n\ge2$, with direction indicators $f_i(x)\in\{0,1\}$. Put $d(x)=\deg_G(x)/n=n^{-1}\sum_i f_i(x)$, $p_i=\mathbb Ef_i$, and $p=\mathbb Ed$. Use normalized Walsh coefficients $\widehat d(A)=\mathbb E[d(x)(-1)^{\sum_{i\in A}x_i}]$. Write $P_m$ for the largest density of a square-free $m$-cube. The statements also hold for a class closed under coordinate-face restriction and relabeling, using its own $P_m$.

## Finite estimates

For $1\le m\le n$, with $\binom{a}{m}=0$ when $a<m$,
$$
 \left(\sum_{A\ne\varnothing}\frac{\binom{n-|A|}{m}}{\binom nm}
                      \widehat d(A)^2\right)^{1/2}
 \le\sqrt{p(P_m-p)}
       +\sqrt{\frac{n-m}{m(n-1)}\,\mathbb E[d(1-d)]}.
 \tag{1}
$$
For $0\le\delta<1$,
$$
 \sum_{|A|\ge(1-\delta)n}\widehat d(A)^2
 \le\frac{\delta}{n}\sum_i p_i(1-p_i)\le\delta p(1-p).
 \tag{2}
$$

For (1), let $S$ be a uniformly random $m$-subset of the axes and $J=[n]\setminus S$. The directional density at a root is $d_S(x)=m^{-1}\sum_{i\in S}f_i(x)$. Its conditional expectation $F(S,x_J)=\mathbb E[d_S\mid S,x_J]$ is the density of an actual face, so $0\le F\le P_m$. Also $\mathbb EF=p$ and $\|F-p\|_2^2\le p(P_m-p)$. At fixed $x$, the population of indicators has mean $d(x)$ and variance $d(x)(1-d(x))$. Sampling without replacement gives
$$
 \mathbb E_{S,x}(d_S(x)-d(x))^2=\frac{n-m}{m(n-1)}\mathbb E_x[d(x)(1-d(x))].
$$
Conditional Jensen and the triangle inequality now bound $\|\mathbb E[d-p\mid S,x_J]\|_2$ by the right side of (1). For fixed $J$, projection retains exactly the Walsh characters with $A\subseteq J$. Averaging Parseval over $J$ gives the left side.

For (2), each direction-$i$ edge status is independent of its own bit, so $\widehat f_i(A)=0$ when $i\in A$. Cauchy–Schwarz gives
$$
 \widehat d(A)^2\le\frac{n-|A|}{n^2}\sum_{i\notin A}\widehat f_i(A)^2.
$$
For $|A|\ge(1-\delta)n$ the multiplier is at most $\delta/n$. These levels exclude the empty character. The remaining squared coefficients for each $i$ sum to at most $\operatorname{Var}(f_i)=p_i(1-p_i)$. Concavity in $p_i$ finishes the proof.

## Every density-maximizing sequence

The maxima $P_n$ decrease to a limit $p_*$ by sampling a uniform coordinate face. Suppose $p(G_n)\to p_*$. For every sequence of integers $0\le k_n=o(n)$,
$$
 \sum_{1\le|A|\le k_n}\widehat d_n(A)^2\longrightarrow0,\qquad
 \sum_{n-k_n\le|A|\le n}\widehat d_n(A)^2\longrightarrow0 .
$$
Choose integers $m_n\to\infty$ with $m_n k_n/n\to0$, for example the integer part of $\sqrt{n/(1+k_n)}$. A union bound gives $\Pr(S\cap A=\varnothing)\ge1-m_n k_n/n$ whenever $|A|\le k_n$. The right side of (1) vanishes. The other endpoint estimate follows from (2). In particular any positive residual variance of the degree density requires intermediate linear frequencies. Asymptotically constant degree at a positive mean excess is consistent with the bounds.

Let $T_n u(x)=n^{-1}\sum_i u(x\oplus e_i)$ be the simple coordinate-flip random walk. For **every** diverging sequence of integer times $t_n$,
$$
                    \|T_n^{t_n}(d_n-p(G_n))\|_2\longrightarrow0.
$$
Take $k_n=\lfloor n/\sqrt{t_n}\rfloor$ when $t_n\le n^2$, and $k_n=1$ otherwise. Both endpoint bands have vanishing mass. At the remaining levels the absolute eigenvalue is at most $1-2(k_n+1)/n$, whose $t_n$-th power tends to zero since $(k_n+1)t_n/n\to\infty$. Parseval proves the convergence even for odd times.

In particular the iterated limit over a fixed number of randomly chosen axes is uniform:
$
 \lim_{t\to\infty}\limsup_{n\to\infty}\|T_n^t(d_n-p(G_n))\|_2=0.
$
Indeed, failure would provide $t_j\to\infty$ and strictly increasing $n_j$ with norms bounded away from zero, contradicting the preceding diagonal statement on that subsequence. Equivalently, every weak subsequential limit on $[0,1]$ of the measures $\sum_{A\ne\varnothing}\widehat d_n(A)^2\,\delta_{|A|/n}$ gives zero mass to both $0$ and $1$. To see the latter claim, a positive endpoint atom would yield a diagonal subsequence and bands of width $o(n)$ carrying positive mass. This mixing assertion concerns the normalized degree observable. Other observables and joint laws may behave differently.

## Single-axis sensitivity at the upper signed endpoint

Suppose in addition the graphs realize the upper signed endpoint of *anisotropic_signed_rigidity.md*. For every fixed $a>0$ and every set $T$ of at least $an$ axes,
$$
                         \|d_T-d\|_2=o(1)
$$
uniformly, since its square is $z_T^{\mathsf T}Cz_T/(4|T|^2)$ in the notation of that theorem. Suppose $\operatorname{Var}(d)\to\sigma^2>0$. There exists $c>0$ such that all but $o(n)$ axes satisfy
$$
                     g_i:=\mathbb E(d(x)-d(x\oplus e_i))^2\ge c.
$$

Indeed, if at least $an$ axes have $g_i<c$ along a subsequence, take their set $T$ and choose a uniform $m$-subset $S\subseteq T$ with $m$ fixed. Sampling within $T$ and the previous uniform estimate give $\mathbb E_S\|d_S-d\|_2\le1/(2\sqrt m)+o(1)$. For any fixed $S$ the conditional cube Poincaré inequality gives
$$
 \|d-\mathbb E[d\mid x_{[n]\setminus S}]\|_2^2\le\tfrac14\sum_{i\in S}g_i\le mc/4.
$$
This follows from Parseval since $g_i=4\sum_{A\ni i}\widehat d(A)^2$. The conditional mean of $d_S$ is at most $P_m$. Averaging over $S$ and using the triangle inequality gives
$$
 \tfrac12\operatorname{Var}(d)\le\mathbb E(d-p)_+
 \le P_m-p+\tfrac12\sqrt{mc}+\tfrac1{2\sqrt m}+o(1).
$$
The left inequality uses $|d-p|\le1$ and $\mathbb E(d-p)=0$. Choose $m$ with $P_m-p_*+1/(2\sqrt m)<\sigma^2/8$, then $c>0$ with $\sqrt{mc}/2<\sigma^2/8$. The limiting inequality is impossible. This choice of $c$ is independent of $a$. Every qualifying axis changes $d$ by at least $\sqrt{c/2}$ on a fraction at least $c/2$ of vertices.

## Degree Fourier mass after an arbitrary macroscopic coordinate projection

At the upper signed endpoint, let $\epsilon=\max_Tz_T^{\mathsf T}Cz_T/n^2$. For each $S\subseteq[n]$ and $B\subseteq S$ define the nonconstant Fourier mass
$
 M(S,B)=\sum_{\substack{A\ne\varnothing\\A\cap S=B}}\widehat d(A)^2.
$
Write $U=B$, $V=S\setminus B$. The following two finite bounds apply whenever their indicated denominators are positive:
$
 \sqrt{M(S,B)}\le\frac{n\sqrt\epsilon}{2|U|}\quad (|U|>0),\qquad
 \sqrt{M(S,B)}\le\frac{n\sqrt\epsilon}{2|V|}
     +\sqrt{p_V(P_{|V|}-p_V)}\quad (|V|>0).
 \tag{3}
$
Here $p_V=\mathbb E d_V$. For the first bound, every $A$ under consideration contains $U$. Each summand $f_i$ in $d_U$ ignores its own bit $i\in U$, so $\widehat d_U(A)=0$ on this entire section. Parseval bounds its mass by $\|d-d_U\|_2^2$. For the second bound, all these $A$ avoid $V$. Their mass is at most the variance of the projection of $d$ onto coordinates outside $V$. The corresponding projection of $d_V$ is the density $F_V$ of a face, with variance at most $p_V(P_{|V|}-p_V)$. Centered conditional projection contracts $L^2$, giving $\sqrt{M(S,B)}\le\|d-d_V\|_2+\sqrt{\operatorname{Var}(F_V)}$. Apply the Gram estimate to each of the displayed norms.

For each fixed $a>0$, uniformly over $|S|\ge an$ and $B\subseteq S$, $M(S,B)\to0$. At least one of $|U|,|V|$ is at least $an/2$. The Gram estimate thus tends to zero, and in the second case $p_V\to p_*$ uniformly by direction-mean homogeneity. In particular all nonconstant individual Walsh coefficients tend uniformly to zero. A stronger observation is that, after reading any prescribed $(1-a)n$ root bits and any fixed $k$ further global parity checks, the conditional expected degree still converges in $L^2$ to its global mean, uniformly in these choices. The characters measurable from those observations form the linear span (over $\mathbf F_2$) of their masks. On the $S$ remaining positions these characters occupy at most $2^k$ fixed sections, each carrying $o(1)$ nonconstant Fourier mass. Orthogonal projection onto the observed information retains precisely these characters.

The same Gram estimate describes the actual degree change under any direction mask. Put $Z=2d-1$. Retain $S$, with $q=|S|/n$, and replace each other row by a parity row with any fixed phase. The old-row contribution to the new centered degree $Z'$ differs from $qZ$ by $z_S^{\mathsf T}X/n$. The new-row contribution is $n^{-1}\sum_{i\notin S}\pm\chi_{[n]\setminus\{i\}}$, a sum of distinct orthogonal characters. Hence
$
                \|Z'-qZ\|_2\le\sqrt\epsilon+\frac{\sqrt{n-|S|}}{n}.
$
Thus on the upper signed endpoint every deterministic mask contracts the whole degree law by its retained fraction under the natural coupling at the same root. The error tends to zero uniformly over masks and parity phases.

The accompanying standalone JavaScript replay obtains all finite density caps by enumeration and checks formulas (1)–(3), sampling variance, face projection, Poincaré, and the degree coupling for every mask and phase on all square-free graphs in dimensions two and three.
