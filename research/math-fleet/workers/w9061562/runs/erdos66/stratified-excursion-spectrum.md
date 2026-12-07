# Pointwise excursion spectrum under stratified prefix rounding

Take one independent selection in each consecutive unit-mass stratum as in [the construction](stratified-quadratic-rounding.md). Write $a_i$ for its indicator, $q_i$ for its marginal and $r_A(n)$ for the ordered two-sum count, including the diagonal. The prescribed profile is $p_i=\tfrac12\sqrt{(1+\log(i+1))/(i+1)}$, and $c=\pi/4$.

Almost surely, the set of subsequential limits of $r_A(n)/\log(n+2)$ is

$$
\{cu:u\ge0,\ I_c(u)\le1\},\qquad
I_c(u)=\tfrac c2(u\log u-u+1),\qquad 0\log0=0 .
$$

The set also satisfies the construction's deterministic prefix discrepancy bound and its almost-sure estimate on long arithmetic progressions. The spectrum agrees with that of [independent selectors](random-excursion-spectrum.md), although two locations in a single stratum cannot both be selected. The proof sharpens the [first short-window estimate](stratified-pointwise-excursions.md).

Fix $u>0$ and $I_c(u)<\alpha<1$. For all sufficiently large dyadic $N$, almost surely the band

$$
\mathcal W_N=[N,N+\lfloor N^\alpha\rfloor]\cap\mathbb Z
$$

contains order $N^{\alpha-I_c(u)}/\sqrt{\log N}$ targets satisfying $r_A(n)=cu\log N+O_{u,\alpha}(1)$. More precisely, the lower bound holds for a sufficiently large fixed tolerance, and the corresponding upper bound holds for every fixed tolerance. The probability-one assertion for these counts is for each fixed pair of parameters. All logarithms are natural.

## Split at a physical stratum boundary

The construction gives $q_i\ll p_i$, $|q_i-p_i|\ll p_i^2$, and uniformly bounded discrepancy of $a-p$ on prefixes. A stratum at size $N$ has length $O(L)$, where $L=\sqrt{N/\log N}$. For any finite set of distinct positions $D$,

$$
\mathbb E\prod_{i\in D}a_i\le\prod_{i\in D}q_i.
$$

The left side vanishes if two positions belong to one stratum. Otherwise independence gives equality.

Let $S$ be the last boundary at or below $N/2$, and condition on the choices at positions $i<S$. Then $N/2-S=O(L)$. For a target $n\in\mathcal W_N$, let $W_n$ count cross pairs $i+y=n$ with $i<S\le y$. There are no pairs with both endpoints below $S$. Both endpoints of every remaining pair are in $[S,n-S]$, which has length $O(L+N^\alpha)$. For a fixed $n$, the unordered distinct pairs in this interval have disjoint vertex sets. Each endpoint has $q_i=O(\sqrt{\log N/N})$, so the sum of their product-probability bounds is

$$
m_N=O((L+N^\alpha)\log N/N).
$$

The distinct-position inequality bounds the probability of at least $K$ such pairs by $m_N^K/K!$, via the expected number of $K$-element subsets of pairs. With $\beta=\min(1/2,1-\alpha)>0$, take a fixed integer $K>\alpha/\beta$. Since $m_N\le N^{-\beta+o(1)}$, a union bound over the band is summable on dyadic $N$. There is at most one diagonal. Almost surely, for all sufficiently large bands,

$$
0\le r_A(n)-2W_n\le 2K+1\quad(n\in\mathcal W_N). \tag{1}
$$

For a high stratum $C$, one draw creates at most one cross pair for target $n$. Denote its conditional success probability by $b_{C,n}$, and set $\lambda_n=\sum_C b_{C,n}$ and $\Lambda_n=\sum_{i<S}p_i p_{n-i}$. Uniformly over band targets and low selections,

$$
\Lambda_n=\tfrac c2\log N+O(1),\qquad
|\lambda_n-\Lambda_n|=O(N^{-1/2}(\log N)^{3/2}),\qquad
\max_C b_{C,n}=O(N^{-1/4}(\log N)^2).                \tag{2}
$$

The full [convolution estimate](local-window-energy.md) gives $c\log n+O(1)$ for this profile, as shown in the first short-window estimate. Removing the middle strip and diagonal in the half-convolution costs $O((L+N^\alpha)\log N/N)=o(1)$. Replacing $q_{n-i}$ by $p_{n-i}$ in $\lambda_n=\sum_{i<S}a_iq_{n-i}$ costs $O((\log N/N)\sqrt{N\log N})$. Abel summation of the remaining error against the monotone sequence $p_{n-i}$ costs $O(\sqrt{\log N/N})$. Finally each relevant high stratum is within distance $O(L)$ of a point in $[N/2,2N]$. Its reflected interval contains $O(1+\sum_{i\le O(L)}p_i)=O(\sqrt{L\log N})$ low selections, by prefix discrepancy and monotonicity. Multiplication by the maximum high marginal proves the last bound.

## Simultaneous overlap for two targets

For $1\le h\le N^\alpha$, consider edges $\{i,i+h\}$ with both endpoints in $\{0,\dots,S-1\}$. For each residue modulo $h$ these are consecutive edges of a path. Alternating the edges along each path gives two matchings. For one matching $M$, put $D_M=\sum_{\{i,j\}\in M}a_i a_j$. On expanding the exponential as a product, all coefficients are nonnegative and the edge endpoints in each term are distinct. Therefore

$$
\mathbb E e^{D_M}\le\prod_{\{i,j\}\in M}(1+(e-1)q_iq_j)
 \le \exp\!\left((e-1)\sum_{i<S}q_iq_{i+h}\right)
 \le \exp(C\log^2 N).
$$

The last step uses Cauchy–Schwarz and $\sum_{i\le3N} q_i^2=O(\log^2 N)$. Markov's inequality, followed by the union over both matchings and all $h\$, shows that outside an exceptional event of probability $O(\exp(-\gamma\log^2 N))$, all of these difference counts are $O(\log^2 N)$. Here $\gamma>0$ is fixed by taking the bound large enough. This event depends only on the low choices.

For distinct $n,m\in\mathcal W_N$, write $v_C$ for the conditional probability that one draw in $C$ hits both targets. A common high point $y$ requires two selected low points $n-y,m-y$ at difference $|n-m|$. On the good low event,

$$
 \sum_C v_C\ll\sqrt{\log N/N}\,\log^2N.             \tag{3}
$$

This bound holds simultaneously for all target pairs.

## Relative point probabilities on complex circles

Under the conditioning, the high strata are independent. The joint generating function of $W_n,W_m$ is the product of factors

$$
 1+(z-1)b_{C,n}+(w-1)b_{C,m}+(z-1)(w-1)v_C .
$$

Fix $R<\infty$. On $|z|,|w|\le R$, each factor equals $1+x_C$ with $\max_C|x_C|=o(1)$, since $v_C\le\min(b_{C,n},b_{C,m})$. The series for $\log(1+x_C)$ has remainder $O_R(|x_C|^2)$. Summing it, and using (2) and (3), bounds the error from the linear independent-Poisson exponent by

$$
 O_R\!\left(\sum_Cv_C+\max_C(b_{C,n}+b_{C,m})
                            (\lambda_n+\lambda_m)\right)
 =O_R(N^{-1/4}(\log N)^3).
$$

Replacing the conditional means by $\Lambda_n,\Lambda_m$ incurs a smaller error by (2). Consequently on the good low event the joint function equals

$$
 \exp((z-1)\Lambda_n+(w-1)\Lambda_m)(1+O_R(\delta_N)),
 \qquad \delta_N=N^{-1/4}(\log N)^3 .                 \tag{4}
$$

The one-variable estimate follows from the same expansion without an overlap term, uniformly over every low realization.

Let $k=\lfloor(cu/2)\log N\rfloor+j$ for a fixed integer shift $j$, and let $\pi_\Lambda(k)=e^{-\Lambda}\Lambda^k/k!$. The Cauchy radius $R_n=k/\Lambda_n$ tends uniformly to $u>0$. In one coordinate the contour bound divided by the target Poisson point probability has factor

$$
 \frac{\exp((R_n-1)\Lambda_n)R_n^{-k}}{\pi_{\Lambda_n}(k)}
   =e^k k! k^{-k}=O(\sqrt{\log N}).
$$

Applying (4) on the two respective circles gives a relative error $O(\delta_N\log N)$ for the two-point probability on the good low event. The exceptional low probability is smaller than every power of $N^{-1}$. Since Stirling gives $\pi_{\Lambda_n}(k)\asymp_{u,j}p_*:=N^{-I_c(u)}/\sqrt{\log N}$ uniformly in $n$, removing the conditioning preserves a uniform relative error $N^{-1/4+o(1)}$. Thus

$$
\begin{aligned}
 \Pr(W_n=k)&=\pi_{\Lambda_n}(k)(1+O(N^{-1/4+o(1)})),\\
 \Pr(W_n=k,W_m=k)&=\pi_{\Lambda_n}(k)\pi_{\Lambda_m}(k)
                     (1+O(N^{-1/4+o(1)})).
\end{aligned}
$$

Here the error notation bounds an absolute relative error of either sign.

Let $Y_j$ count band targets with this value of $W_n$. Its expectation is comparable to $|\mathcal W_N|p_*$, and its relative variance is

$$
 O((|\mathcal W_N|p_*)^{-1}) + N^{-1/4+o(1)}.
$$

For $I_c(u)<\alpha$, this is summable on dyadic $N$. Chebyshev and Borel–Cantelli give $Y_j/\mathbb EY_j\to1$ almost surely. Equation (1) transfers the lower count for $j=0$ to the ordered representations. For a fixed tolerance in $r_A(n)-cu\log N$, (1) restricts $j$ to a fixed finite set, proving the upper count as well.

## The upper tail on every integer and the spectrum

For each individual large $n$, choose its own last boundary $S_n\le n/2$. The middle interval $[S_n,n-S_n]$ now has length $O(\sqrt{n/\log n})$ and prescribed mass $O(1)$, so every realization has $0\le r_A(n)-2W_n\le C$ for an absolute constant, with $W_n$ taken at this split. Conditional on low choices, $W_n$ is a sum of independent Bernoulli variables with total mean $(c/2)\log n+O(1)$ uniformly in the choices. Its generating function at any real $u>0$ is at most $\exp((u-1)\lambda_n)$, since $1+x\le e^x$.

For $u>1$, Markov's inequality bounds the probability that $r_A(n)\ge cu\log n$ by $O_u(n^{-I_c(u)})$. For $0<u<1$, the analogous bound holds for $r_A(n)\le cu\log n$, using the decreasing function $u^{W_n}$. The bounded middle correction and integer rounding affect only the constant. Summing over all $n$ excludes either corresponding tail whenever $I_c(u)>1$, almost surely. Countably many thresholds suffice, and one large upper threshold ensures boundedness. Conversely, for each $u>0$ with $I_c(u)<1$, choose a fixed $\alpha\in(I_c(u),1)$ to obtain a subsequence converging to $cu$ from the band theorem. Taking a countable dense set and then closure supplies the boundary points, including zero for the prescribed $c=\pi/4$. By the [quadratic expansion](stratified-quadratic-rounding.md), the mixed term is bounded and $(p*p)(n)=c\log(n+2)+O(1)$. The subsequential limits of $((a-p)*(a-p))(n)/\log(n+2)$ are consequently the displayed spectrum translated by $-c$.
