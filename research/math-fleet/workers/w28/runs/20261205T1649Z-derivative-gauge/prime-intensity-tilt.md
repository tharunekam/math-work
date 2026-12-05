# Changing prime inclusion probabilities at a positive-derivative centre

For \(s>0\), take independent prime marks \(B_{p,s}\) with probabilities \(q_{p,s}=s/(p-1+s)\). Write

\[
X_s=\prod_p(1-1/p)^{B_{p,s}},\qquad \mu_s=\operatorname{Law}(X_s),\qquad
\kappa(s)=\frac{\log s}{\log2}-(s-1).
\]
The product is positive almost surely because the series of expected logarithmic decrements converges. At \(s=1\) this is the usual limiting totient-ratio law. In what follows \(I\) is a fixed bounded interval of positive length, \(h\downarrow0\), and \(H=1/h\).

**Theorem.** Suppose \(x\in(0,1)\) has finite upper symmetric density for \(\mu_1\). For every fixed \(0<s<1\),

\[
 \frac{\mu_s(x+hI)}h\ll_{x,I,s}(\log H)^{\kappa(s)}.
\]

If the ordinary CDF derivative for \(\mu_1\) at \(x\) exists and is finite and strictly positive, then, for every fixed \(1<s\le2\),

\[
 \frac{\mu_s(x+hI)}h\gg_{x,I,s}(\log H)^{\kappa(s)}.
\]

Thus both one-sided derivatives of the thinned laws vanish. In the second case the lower densities from both sides are infinite for every \(1<s<2\). Indeed \(\kappa(s)<0\) for \(0<s<1\), and strict concavity and \(\kappa(1)=\kappa(2)=0\) give \(\kappa(s)>0\) on \((1,2)\). At \(s=2\) both lower densities are strictly positive. At \(s=3/2\) the positive exponent is \(\log(3/2)/\log 2-1/2=0.0849625\ldots\).

## Separation of finite products

Write \(r_d=\varphi(d)/d\) for squarefree \(d\), and \(V(P)=\prod_{p\le P}(1-1/p)\). Finite upper density at \(x\) implies

\[
 |r_d-x|\ge \frac{c_x}{d\log(2d)}\quad\hbox{for every squarefree }d.
\tag{1}
\]

First, an attained centre \(x=r_d\) has infinite upper density. Prescribe its finite pattern up to \(P=h^{-2}\). For all large \(H\) this event has probability \(V(P)/\varphi(d)\gg_d1/\log H\) by Mertens. Independently, the omitted ratio loss is at most \(\sum_{p>P}B_{p,1}/p\), of mean \(O(1/P)\); it is at most \(h\) with probability tending to one. For general \(d\to\infty\), prescribe its pattern through \(d^2\), of probability \(\gg u_d=1/[d\log(2d)]\). At least half of this cylinder falls within \(O(d^{-2})\) of \(r_d\) by the same tail bound. If \(|r_d-x|=o(u_d)\) along any sequence, balls about \(x\) of radius \(|r_d-x|+O(d^{-2})=o(u_d)\) would have mass \(\gg u_d\). Finite upper density rules this out. The finitely many remaining distances are positive, proving (1). The separation is against totient ratios and places no restriction on approximations by other rationals.

## Number of selected primes in a near hit

In fact (1) gives a uniform rank gap. There exists a finite \(K_x\) such that every squarefree \(m\) satisfies

\[
 |r_m-x|\ge \exp[-K_x2^{\omega(m)}].
 \tag{2}
\]

Write \(p_1<\cdots<p_r\) for its support, \(d_j=\prod_{i\le j}p_i\), \(g_j=|r_{d_j}-x|\), and \(e=g_r>0\). Begin at \(j=0\). Stop as soon as \(g_j\le2e\), which must occur by \(j=r\). Before a stop, monotonicity \(r_{d_j}\ge r_m\) gives \(r_{d_j}>x+2e\). Thus

\[
 \sum_{k=1}^{r-j}\frac1{p_{j+k}}\ge r_{d_j}-r_m
 \ge g_j-e>\frac{g_j}2\ge\frac{c_x}{2d_j\log(2d_j)}.
\]

Since \(\sum_{k\ge1}k^{-2}<2\), some \(1\le k\le r-j\) satisfies \(p_{j+k}\le (4/c_x) k^2 d_j\log(2d_j)\). Advance by the entire block of \(k\) primes. Every prime in it satisfies the same upper bound because the primes increase. With \(u_j=\log(2d_j)\) we obtain, for a constant \(A\ge1\) depending only on \(c_x\),

\[
 u_{j+k}\le(k+1)u_j+k\{\log u_j+2\log k+A\}.
 \tag{3}
\]

The initial value \(u_0=\log 2\) is positive. First use \(\log u_j\le u_j\) in (3). It gives \(1+u_{j+k}\le [2k+2+k(2\log k+A)](1+u_j)\). This bracket is bounded by \(B^k\) for a fixed \(B\ge2\) and all positive integers \(k\), since its growth is \(O_A(k\log(2k))\). Iteration gives \(1+u_j\le(1+u_0)B^j\) at every block boundary. Therefore \(\log u_j\le A'(1+j)\) for a fixed \(A'\).

Now divide (3) by \(2^{j+k}\). Since \((k+1)/2^k\le1\) and \(\sup_{k\ge1}k(1+\log k)/2^k<\infty\),

\[
 \frac{u_{j+k}}{2^{j+k}}\le\frac{u_j}{2^j}+A''(1+j)2^{-j}.
\]

The starting indices of the blocks are distinct. Summability of \((1+j)2^{-j}\) gives \(u_j\le C_x2^j\) at every block boundary. At the stopping index, possibly zero, (1) gives \(2e\ge c_x/(d_j u_j)\). Therefore \(\log(1/e)\le u_j+\log u_j+O_x(1)\le K_x2^r\). This includes the empty product and proves (2).

In particular, for every fixed \(C>0\), all patterns with \(|r_m-x|\le Ch\) satisfy \(2^{\omega(m)}\gg_{x,C}\log H\) at every sufficiently small \(h\). This proof applies to irrationals, including Liouville irrationals under the finite-upper-density hypothesis.

**Explicit rational specialization.** For \(x=a/b\), \(b\ge1\), assume no increasing-prime prefix of \(m\) attains \(x\). Then

\[
 |r_m-a/b|\ge \frac{1}{2b(16b)^{2^{\omega(m)}}}.
\]

Use \(g_j\ge1/(bd_j)\). Before stopping, the remaining reciprocal sum exceeds \(1/(2bd_j)\). Since \(\sum_{k\ge1}2^{-k}=1\), some \(p_{j+k}\le2^{k+1}bd_j\). With \(t_j=\log d_j\) this gives \(t_{j+k}\le(k+1)t_j+k\log(2b)+k^2\log2\). Now \(k/2^k\le1/2\), \(k^2/2^k\le3/2\), and \((k+1)/2^k\le1\). Dividing by \(2^{j+k}\) and summing the resulting errors over starting indices gives \(t_j/2^j\le\log(2b)+3\log2=\log(16b)\). The stop condition implies \(2e\ge1/(bd_j)\), proving the formula. For nonattained rationals no density assumption is required. This improves the rank dependence of the earlier bound with exponent \(O_b(2^r\log(2r))\). The earlier formula may be sharper at small ranks.

## Change of probability and transfer to the full law

Let \(R_{P,s}\) be the prefix of \(X_s\) through \(P\). A pattern \(m\) has likelihood ratio, comparing the \(s\)-prefix to the ordinary prefix,

\[
 \frac{s^{\omega(m)}}{D_s(P)},\qquad
 D_s(P)=\prod_{p\le P}\left(1+\frac{s-1}{p}\right)
 \sim C_s(\log P)^{s-1},
\]

where

\[
C_s=e^{\gamma(s-1)}\prod_p\left(1+\frac{s-1}{p}\right)(1-1/p)^{s-1}\in(0,\infty).
\]

The finite likelihood formula follows from the independent odds. The infinite product for \(C_s\) converges since its logarithmic terms are \(O_s(p^{-2})\), and Mertens' product theorem evaluates the remaining factor.

Take \(P=H^3\). For each fixed \(s>0\) and fixed \(\epsilon>0\),

\[
 \Pr(R_{P,s}-X_s>\epsilon h)
 \le (\epsilon h)^{-1}\sum_{p>P}q_{p,s}/p\ll_{s,\epsilon}h^2.
\tag{4}
\]

Here \(0\le R_{P,s}-X_s\le\sum_{p>P}B_{p,s}/p\). Under finite upper density the ordinary prefix mass of any fixed bounded \(x+hJ\) is \(O_J(h)\) by (4) and a fixed enlargement. With positive ordinary derivative, its mass is \(\gg_J h\) for every fixed interval \(J\) of positive length, by (4) and a strictly interior subinterval. A derivative at \(x\) gives the required full mass of each translated subinterval by subtracting the two CDF increments from \(x\).

At every prefix in such a window, (2) and \(\log P=3\log H\) bound its likelihood ratio above by \(O((\log H)^{\kappa(s)})\) for \(s<1\) and below by \(\gg(\log H)^{\kappa(s)}\) for \(s>1\). Indeed \(s^{\omega(m)}=(2^{\omega(m)})^{\log s/\log2}\). Sum over the window. For the upper bound enlarge \(I\) by a fixed margin and add the error from (4). For the lower bound use a positive-length closed interval strictly inside \(I\) and subtract the same error. Since \(h^2=o(h(\log H)^v)\) for every fixed real \(v\), this proves both claims for every endpoint convention.

## Consequence for convolution and the remaining question

For \(1<s\le2\), take independent copies with laws \(\mu_1\) and \(\mu_{s-1}\). Their sets of marked primes are disjoint with probability

\[
 \Delta_s=\prod_p\left(1-\frac{s-1}{p(p+s-2)}\right)>0.
\]

Conditional on disjointness, the merged set has independent odds \(s/(p-1)\). The law of the product of the two random ratios therefore dominates \(\Delta_s\mu_s\). A finite positive ordinary derivative at \(x\) would force both lower densities of this convolution at \(x\) to grow with the same positive logarithmic exponent for \(1<s<2\). At \(s=2\) the convolution of two ordinary laws has a strictly positive lower density on each side. To exclude that derivative, it suffices to exhibit a bounded one-sided density subsequence at \(x\) for any one of these tilted laws or convolutions with \(1<s<2\). At \(s=2\), a subsequence with density tending to zero suffices. The estimate at \(x\) for \(\mu_1\) gives no such upper bound for the translated arguments \(x/z\) in the convolution integral. Infinite lower density is compatible with finite total mass, since \(h(\log H)^{\kappa(s)}\to0\).

The boundary points are determined directly. At zero, \(\mathbb E X_s^{-t}<\infty\) for every fixed \(t>1\), since the prime factors in its moment product differ from one by \(O_{s,t}(p^{-2})\). Hence \(\mu_s([0,h])=O_{s,t}(h^t)\). At one, the empty pattern through \(h^{-2}\) and its small independent tail give left density tending to infinity for each \(s>0\). The existence of a finite positive derivative for \(\mu_1\) at an interior centre remains open.
