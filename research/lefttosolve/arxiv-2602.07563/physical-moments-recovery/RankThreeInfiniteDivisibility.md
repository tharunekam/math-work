# Infinite divisibility of the minimum rank-three matching cost

For every rectangular board of independent unit-rate exponential entries with integers $m,n\ge3$, the minimum cost $C_{3,m,n}$ of a three-edge matching is infinitely divisible on the nonnegative real line. Its Lévy density is strictly positive at every positive jump size. This also proves strict positivity of all its cumulants. The argument uses the physical transform from Wästlund’s recurrence, with the zero and pole evaluations established in [RankThreeZeros.md](RankThreeZeros.md). The complete all-order cumulant proof based on a disk estimate is in [RankThreeAllRectangles.md](RankThreeAllRectangles.md).

## Three poles lie strictly to the left of every zero

Write $z_1<mn/2$ for the simple positive first root of $P(t)=J(t)-t^2$ and $z_2,z_3$ for the other roots, counted with multiplicity. The six positive denominator roots from Wästlund’s equation (36) are divided into
$$
 A=\{mn/3,\ (m-1)n/2,\ m(n-1)/2\},\qquad
 B=\{(m-2)n,\ (m-1)(n-1),\ m(n-2)\}.
$$
Keep multiplicities in both lists. Each $a\in A$ belongs to $(0,mn/2)$ and $P(a)>0$ by the evaluations in the companion note. As $P(t)$ changes sign exactly once in that interval, $a<z_1$ for all three values.

We claim $\Re z_j\ge z_1$ for every $j$. The polynomial $P(-t)$ has strictly positive coefficients for $t\ge0$. Its constant and linear coefficients are positive, its quadratic coefficient is $5mn-2m-2n-1>0$, and its cubic coefficient is $2$. Thus any other real zeros are positive and exceed $z_1$ by uniqueness of the least-modulus root. If the other two are nonreal, they form a conjugate pair. Their common real part equals $(S-z_1)/2$, where Vieta’s relation gives
$$
 S=(5mn-2m-2n-1)/2>3mn/2.
$$
The strict inequality follows from $2mn-2m-2n-1>0$ on this domain. Since $z_1<mn/2$, the conjugate pair has real part greater than $mn/2$. This proves the claim in both cases.

## The Lévy density

For $x>0$ set
$$
 K(x)=\sum_{a\in A}e^{-ax}+\sum_{b\in B}e^{-bx}
       -\sum_{j=1}^3e^{-z_jx}.
$$
Conjugate zeros make the last sum real. Its value is at most $3e^{-z_1x}$, which is strictly less than the sum over $A$. Therefore $K(x)>\sum_{b\in B}e^{-bx}>0$. We have $K(x)\to3$ as $x\downarrow0$ and exponential decay as $x\to\infty$. In particular $\nu(dx)=K(x)\,dx/x$ satisfies $\int(1\wedge x)\nu(dx)<\infty$.

For $s\ge0$ the factorization of the normalized Laplace transform, including the constant that gives $F(0)=1$, is
$$
 \mathbb E e^{-sC_{3,m,n}}
 =\frac{\prod_{j=1}^3(1+s/z_j)}
        {\prod_{a\in A}(1+s/a)\prod_{b\in B}(1+s/b)} .
$$
For $\Re w>0$, integrating $1/(w+t)=\int_0^\infty e^{-(w+t)x}\,dx$ over $0\le t\le s$ gives the continuous-at-zero identity
$$
 \log(1+s/w)=\int_0^\infty (1-e^{-sx})e^{-wx}\frac{dx}{x}.
$$
Substitution in the normalized factorization yields the exact Laplace exponent
$$
 -\log\mathbb E e^{-sC_{3,m,n}}
 =\int_0^\infty (1-e^{-sx})\,\nu(dx).
$$
This is the Lévy–Khintchine representation with zero drift and zero killing. For example, dividing $\nu$ by any integer $h\ge1$ gives a subordinator increment whose $h$-fold convolution recovers the matching cost. This proves infinite divisibility. It also gives a strict quantitative lower bound at every order $p\ge1$ by differentiation:
$$
 \kappa_p(C_{3,m,n})=\int_0^\infty x^{p-1}K(x)\,dx
       >(p-1)!\sum_{b\in B} b^{-p}.
$$
All integrals converge, including the first-order integral, by the endpoint bounds on $K$.

At rank one the cost itself is exponential. At rank two, formula (36)'s rank-two predecessor has two surviving exponential poles at $(m-1)n$ and $m(n-1)$ and a single positive zero at $mn$, strictly beyond the pole $mn/2$. The same logarithmic comparison gives infinite divisibility for every rank-two rectangle. In particular this resolves the infinite-divisibility property for every feasible matching rank at most three.

Johan Wästlund, *Moment generating functions in combinatorial optimization: Bipartite matching*, §4.3 and equations (36)–(39), supplies the rational transform and the published rank-three disk comparison. Alm and Sorkin's earlier exact assignment work also determines Laplace transforms. [Wästlund](https://arxiv.org/abs/2602.07563) · [Alm and Sorkin](https://doi.org/10.1017/S0963548302005114).
