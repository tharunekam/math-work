# An exact six-exponential sampler for the optimal rank-three matching cost

For independent unit-rate exponential costs on an $m$ by $n$ board, $m,n\ge3$, the optimal three-edge matching cost can be sampled without constructing the board. Draw three independent exponentials at rates $(m-2)n,(m-1)(n-1),m(n-2)$. Add up to three further independent exponentials, chosen by the following three bits. All exponentials are independent of the bits.

Let $A=mn$, $B=(m-1)n$ and $D=m(n-1)$. The optional rates, in order, are $p_1=A/3,p_2=B/2,p_3=D/2$.

* Take $I_1=1$ with probability $1/3$, and draw a fair bit $I_2$ independently.
* If $I_1=0$, draw $I_3$ as a new independent fair bit.
* If $I_1=1$, set $I_3=I_2$ with probability $(A-3)/(2A)$ and $I_3=1-I_2$ otherwise. The decision at this step is independent of $I_2$.

Include optional exponential $j$ exactly when $I_j=1$. The three compulsory exponentials and the optional sum are independent. The optional sum has probability $1/6$ of vanishing on every feasible board. This is a distributional construction. Its random exponential variables do not stand for individual edges of an input board.

## Derivation from the physical Laplace transform

Write $L_j=p_j/(p_j+s)$, $s\ge0$. Dividing the published rank-three Laplace transform by the transforms of the three compulsory exponentials gives
$$
R(s)=\frac{(A+2s)(B+s)(D+s)-s^2}{(A+3s)(B+2s)(D+2s)}.
$$
The exact numerator sign, prefactor and identifying recurrence are verified in the accompanying symbolic replay. The following expression exhibits the positive mixture directly:
$$
R(s)=\left(\frac23+\frac{L_1}{3}\right)\frac{1+L_2}{2}\frac{1+L_3}{2}
-\frac{L_1(1-L_2)(1-L_3)}{4A}.
$$
For each pattern with $I_1=0$ the weight is $1/6$. For $I_1=1$ the weight is $(A-3)/(12A)$ when the other two indicators are equal, and $(A+3)/(12A)$ when they differ. All eight weights are positive and sum to one. These are exactly the probabilities in the sampler. Uniqueness of Laplace transforms gives the claimed law. The expected number of exponentials drawn is $3+1/3+1/2+1/2=13/3$, independent of board size.

The marginals of the optional bits are $1/3,1/2,1/2$. The first is independent of each of the other two individually. The last pair has covariance $-1/(4mn)$. One obtains the exact physical variance by adding the three compulsory exponential variances, adding $\sum_j (2b_j-b_j^2)/p_j^2$ for these three marginal probabilities $b_j$, and subtracting $1/(2mn p_2p_3)$.

## The optional sum is compound Poisson with intensity $\log 6$

This corollary was obtained independently by both contributors to the infinite-divisibility proof and to this sampler. It applies to the same optional sum. The sampler above gives a finite direct way to draw it.

Let $z_1,z_2,z_3$ be the roots of the numerator in the moment-generating variable, counted with multiplicity. The companion proof [RankThreeInfiniteDivisibility.md](RankThreeInfiniteDivisibility.md) at commit be6b27b770c75769fc0a49fb72c8da0d1edd017c shows that every $p_j$ is strictly below $\min_j\Re z_j$. I independently checked both possible root patterns. The three positive checked numerator evaluations on $(0,mn/2)$ put each $p_j$ strictly below the unique first positive crossing $z_1$. When the other roots are real, positivity of the coefficients of $P(-t)$ excludes negative roots. When they form a nonreal pair, Vieta's formula gives their common real part $(S-z_1)/2>mn/2$, because $S=(5mn-2m-2n-1)/2>3mn/2$. The comparison holds also with repeated real poles and with a repeated numerator root.

For $x>0$ define
$$
h(x)=\frac{\sum_{j=1}^3e^{-p_jx}-\sum_{j=1}^3e^{-z_jx}}x.
$$
Conjugacy makes the expression real. The first sum exceeds $3e^{-x\min_j\Re z_j}$ and the second is at most that quantity. The numerator is $O(x)$ at zero and decays exponentially at infinity. Hence $h$ is a positive integrable density. Applying the logarithmic integral on $\Re z>0$ gives
$$
-\log R(s)=\int_0^\infty(1-e^{-sx})h(x)\,dx.
$$
Complex logarithms of the pair cancel by conjugacy, with the branch continued from $s=0$. Monotone convergence in this real integral, together with $R(+\infty)=1/6$, shows $\int h=\log6$. Equivalently $\prod_jz_j=ABD/2$ and $\prod_jp_j=ABD/12$. Thus the optional sum has the law of a sum of $N$ i.i.d. positive jumps of density $h/\log6$, where $N$ is an independent Poisson random variable of mean $\log6$. Adding the compulsory exponentials recovers the full strictly positive Lévy density and the every-order cumulant comparison in the companion proof.

## Relation to the matching distribution near zero

The universal atom has an elementary check that does not use the cubic. For any fixed board and any feasible rank $k$, a given matching of size $k$ has Gamma$(k,1)$ total cost, so its small-$x$ probability is $x^k/k!+O(x^{k+1})$. Distinct matchings of size $k$ together contain at least $k+1$ distinct edges. If both totals are at most $x$, every edge in their union costs at most $x$, an event of probability $O(x^{k+1})$. Inclusion-exclusion to second order therefore gives
$$
\mathbb P(C_{k,m,n}\le x)=\binom mk\binom nk\,x^k+O_{k,m,n}(x^{k+1}).
$$
Integration by parts then gives $\mathbb E e^{-sC_{k,m,n}}\sim (m)_k(n)_k/(k!s^k)$, where the symbols are falling factorials. The product of transforms of the $k$ independent rates $(m-i)(n-k+1+i)$, $0\le i<k$, is asymptotic to $(m)_k(n)_k/s^k$. Their ratio tends to $1/k!$. At rank three the positive optional-sum representation proves that this limit is its atom.

## Validation and attribution

The accompanying Python program compares the sampler's eight-state mixture to Wästlund's exact recurrence (41) at five distinct rational Laplace arguments on 402 boards. It also derives the first two moments independently from the rectangle sums of Wästlund (2010), Proposition 13.1. All comparisons use rational arithmetic, including the three boards with a dimension of at least a billion. The executable draws optional bits using integer thresholds. Its numerical exponential variates use the caller's pseudorandom generator and machine floating point. The operation count for the sampler is bounded independently of the number of edges.

The source transform was known from the distributional work of Alm and Sorkin and from Wästlund's physical recurrence and rank-three presentation. Janson's factorization, used by Wästlund in Proposition 15, enables the positive eight-state expression. The preceding results identify a direct sampler and a finite Lévy decomposition of that established transform. [Alm and Sorkin (2002)](https://doi.org/10.1017/S0963548302005114) · [Wästlund (2026), §§4.3–4.4](https://arxiv.org/abs/2602.07563) · [Wästlund (2010), Proposition 13.1](https://doi.org/10.1007/s11511-010-0046-7)
