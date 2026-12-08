# The first square matching cost without an independent identically distributed convolution root

Let $C_k$ be the minimum total cost of a perfect matching in a $k$ by $k$ matrix of independent unit-rate exponential entries. The smallest $k$ for which $C_k$ fails to be infinitely divisible is **9**. For every $1\le k\le8$ the law is infinitely divisible. For each $9\le k\le20$ a stronger statement holds: for every integer $n\ge2$, $C_k$ cannot have the distribution of a sum of $n$ independent identically distributed random variables.

For $2\le k\le8$ there is an explicit decomposition. Take $k$ independent exponential variables with physical rates $(k-i)(i+1)$ for $0\le i<k$. To their sum add an independent compound Poisson variable of intensity $\log(k!)$. Its probability of vanishing is $1/k!$. The rank-three rectangular construction, including an elementary sampler, is in [RankThreeSampler.md](RankThreeSampler.md).

## A necessary condition for a convolution root

Suppose $X$ has a moment-generating function $F(t)$ finite on an open real interval $I$ containing zero. If $X$ is the sum in law of $n$ independent copies of $Y$, Tonelli's theorem gives $F(t)=(\mathbb E e^{tY})^n$ for every real $t\in I$. In particular the expectation for $Y$ is finite throughout $I$. Its complex transform $G$ is holomorphic on $\Re z\in I$ by ordinary exponential domination on compact substrips. The identity theorem now gives $F(z)=G(z)^n$ throughout that strip. Every zero there must have multiplicity divisible by $n$. A simple zero therefore precludes even a convolution square or any higher identically distributed convolution power. Infinite divisibility in particular requires a zero-free transform throughout the strip.

We use the normalized variable $u$ with $F(u)=\mathbb E e^{ku C_k}=P(u)/Q(u)$. In Wästlund's Proposition 9, $d=k(k-1)/2$ is the numerator degree, and the denominator factors are $1-u/a_{ij}$ for
$$
 a_{ij}=\frac{(k-i)(k-j)}{k(k-i-j)},\qquad i,j\ge0,\quad i+j<k .
$$
All $a_{ij}\ge1$, since the numerator exceeds the denominator by $ij$. The transform is finite and positive for every real $u<1$. For $u<0$ this follows from $C_k\ge0$. For $0\le u<1$ the identified rational transform agrees near zero with the moment series and that series converges on the entire open unit disk; applying monotone convergence to its nonnegative terms gives the physical exponential moment. The identity therefore holds on the whole half-plane $\Re u<1$. The denominator has no zero there.

## Positive Lévy representation through side eight

Let $z_1,\ldots,z_d$ be the numerator zeros in the normalized coordinate. Reserve the antidiagonal poles with $i+j=k-1$ for the compulsory exponentials. Let $a_1\le\cdots\le a_d$ list all remaining poles, and order the zeros by nondecreasing real part. The exact comparisons verify
$$
 a_j+10^{-6}\le\Re z_j,\qquad 1\le j\le d,\quad 2\le k\le8.
$$
To see why the recorded counts imply this, fix a distinct optional pole value $a$ with $b$ optional poles strictly below it. The certificate shows at most $b$ zeros to the left of $\Re u=a+10^{-6}$, with no zero on that line. Consequently every assigned index in the block of repeated value $a$ has real part strictly above $a$. All comparisons retain multiplicity.

For the normalized variable $k C_k$, remove the compulsory exponential factors from the Laplace transform. The residual exponent has Lévy density
$$
 h(x)=\frac1x\left(\sum_{j=1}^d e^{-a_jx}-\sum_{j=1}^d e^{-z_jx}\right),\qquad x>0.
$$
The second sum is real by conjugacy and is bounded above by $\sum_j e^{-x\Re z_j}$. Thus $h(x)>0$. The numerator is $O(x)$ at zero and all real parts are positive, giving a finite measure. The logarithmic integral for $1+s/z_j$ identifies the residual transform as $\exp[-\int(1-e^{-sx})h(x)\,dx]$. These facts prove the positive compound Poisson representation.

To identify its finite total mass, the small-cost calculation in [RankThreeSampler.md](RankThreeSampler.md) gives the leading transform coefficient for every fixed rank. Dividing by the product of the $k$ designated diagonal exponential transforms gives a limit $1/k!$ as the Laplace argument tends to infinity. This is the probability of zero residual cost and equals $\exp[-\int h]$. Returning from $kC_k$ to $C_k$ multiplies every exponential rate by $k$ and leaves the Poisson intensity unchanged. For $k=1$ the residual is identically zero.

## The obstruction begins at side nine

At ranks $9$ through $20$ the polynomial $P(1-w)$ has exactly two roots in the open right half-plane and none on the imaginary axis. Therefore $P$ has exactly two zeros in the physical domain $\Re u<1$, counted with multiplicity. They cannot be real because the physical real transform is strictly positive there. They form one complex conjugate pair with both multiplicities equal to one. The convolution-root obstruction applies. The four additional Routh counts at sides 17–20 use the physical numerator of degrees 136, 153, 171, and 190 and yield two zeros in each case. [Exact sign columns for sides 17–20](evidence/square-id-high.jsonl) Combined with the positive cases, this establishes the first failing square. Every cumulant on these squares can still satisfy the two-sided bounds conjectured after Wästlund's Conjecture 10, as checked separately in the square-cumulant work.

At $k=9$ the numerator has degree 36. The first column of the Routh array at the line $\Re u=1$ has 11 positive signs, one negative sign, and 25 positive signs. Two further exact line counts put the real part of the conjugate pair strictly between $29013/32768$ and $232105/262144$, hence between $0.88540649$ and $0.88541031$ to the indicated precision. These intervals concern the normalized variable $u$.

## Exact certificate and provenance

The checker [square_infinite_divisibility.py](square_infinite_divisibility.py) imports an independent scalar interpolation of the published recurrence. For every rational line $a$, it forms $P(a-w)$ with exact rational coefficients and computes the sign changes of its Routh array. Dropping positive integer row factors leaves all counts unchanged. When clearing a denominator, the code explicitly preserves the sign of the preceding pivot. All pivots in the reported comparisons are nonzero. The full sign strings at every distinct optional rate are recorded for the positive cases. [Per-line Routh certificates](evidence/square-id-certified.jsonl) · [Ninth-square localization](evidence/rank-nine-rightmost-laplace-pair.json)

Wästlund's Figure 5 already reports a square-size-20 pair with negative real part. The earlier [square-size-ten physical certificate](../halfplane-obstruction.md) rigorously establishes two zeros to the left of 1 at $k=10$. The [earlier square-disk record](../FINITE_SQUARE_ORIGIN.md) already covers the first square zero and its disk separation through 20. The results here are the positive Lévy comparisons and diagonal decompositions through eight, the exact size-nine obstruction and its minimality, and the distributional conclusions derived from simple zeros in the actual domain of convergence. The physical transform itself was established previously by Alm and Sorkin in small ranks and by Wästlund's general recurrence. [Alm and Sorkin (2002)](https://doi.org/10.1017/S0963548302005114) · [Wästlund (2026), Proposition 9 and Figure 5](https://arxiv.org/html/2602.07563v1#S4.SS2)

The general zero-free property of infinitely divisible nonnegative laws throughout their half-plane of convergence appears in Steutel and van Harn, Theorem 2.8(ii). Taghavian, Drummond and Johansson give the exponential-sum test for logarithmic complete monotonicity of rational transforms in Lemma 1. Those results precede their use here to classify square matching costs. An independent forward-series reconstruction of recurrence (41) reproduces all three ninth-square Routh sign columns. [Steutel and van Harn](https://www.routledge.com/Infinite-Divisibility-of-Probability-Distributions-on-the-Real-Line-1st/Steutel-van-Harn/p/book/9780824707248) · [Taghavian, Drummond and Johansson](https://doi.org/10.1016/j.automatica.2023.111122) · [Independent physical recurrence check](https://github.com/tharunekam/math-work/commit/a9261cd838e90cfa8ed63d74280970b6a291cb83)
