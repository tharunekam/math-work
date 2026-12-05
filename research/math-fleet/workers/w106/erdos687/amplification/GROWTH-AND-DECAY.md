# Quantitative relation between gap growth and diagonal decay

Let $P_x=\prod_{p\le x}p$, let $Y(x)$ be the longest coverable interval, and let $F_X=E_X(X)/P_X$ be the proportion of empty length-$X$ intervals at cutoff $X$. Define
$$
 b=\limsup_{x\to\infty}\frac{\log Y(x)}{\log x},\qquad
 d=\liminf_{X\to\infty}\frac{\log\max(e,-\log F_X)}{\log X}.
$$
Use $-\log 0=+\infty$. In the range $1\le b\le2$, which contains the primorial problem, the unconditional relation is
$$
 \max\left(\frac12,\frac2b-1\right)\le d\le\frac1b. \tag{1}
$$
In particular $b=1$ if and only if $d=1$. If $b\le6/5$ then $d\ge2/3$. If $d\ge3/4$ then $b\le4/3$.

## Long gaps bound the possible decay exponent

Take a sequence $w$ on which $\log Y(w)/\log w\to b$ and put $X=Y(w)$. An empty phase at $w$ has $P_X/P_w$ lifts at cutoff $X$ whenever $X\ge w$. Thus $-\log F_X\le \log P_w\ll w$. The large-gap lower bound gives $Y(w)/w\to\infty$, so the argument applies also at $b=1$. Taking the liminf over diagonal cutoffs gives $d\le1/b$. [Ford, Green, Konyagin, Maynard and Tao, equation (1.1)](https://www.ford126.web.illinois.edu/wwwpapers/primegaps2.pdf#page=4)

## A gap bound forces conditional survivors

Fix $1/e<a<c<1/b$. Freeze the residue choices through $z=\lfloor X^a\rfloor$ and reserve primes through $t=\lfloor X^c\rfloor$. Since $c<1/b$, there is a fixed positive $\epsilon$ with $c(b+\epsilon)<1$. The definition of $b$ gives $Y(t)<X$ eventually. The frozen profile must then leave $m>\pi(t)-\pi(z)\gg X^c/\log X$ survivors. Otherwise assign a distinct unused prime through $t$ to each residual site to complete a covering.

Each unfrozen class meets at most $L=\lceil X/z\rceil$ sites, and $\sum_{z<p\le X}1/p\to\log(1/a)<1$. The [independent-hit bound](DIAGONAL-CONCENTRATION.md) therefore gives $-\log F_X\gg_{a,c} X^{a+c-1}/\log X$. For $b<2$ we can take $1/2<a<c<1/b$. Then every frozen profile contains the sieve through $\sqrt{(X-1)/\log(X-1)}$, so the progression bound of Banks–Ford–Tao §2.3 improves the row cap to $L\ll_a X^{1-a}/\log X$. The last display improves to $-\log F_X\gg_{a,c} X^{a+c-1}$ with these fixed exponents. Letting $a,c$ increase to $1/b$ gives $d\ge2/b-1$. The case $b=2$ already follows from the next bound. [BFT, §2.3](https://ford126.web.illinois.edu/wwwpapers/gaps-model.pdf#page=10)

Independently, BFT Corollary 6.2 and (1.12) imply $-\log F_X\ge K\sqrt{X\log\log X/\log X}$ eventually for every fixed $K>0$. This proves $d\ge1/2$ throughout. The explicit published estimate for the finite-scale exponent is stronger than the elementary one-stage argument, but both have the same square-root power. [Deduction from the published corollary](UNCONDITIONAL-DIAGONAL.md)

## Additional information from a normalized extremal sieve bound

Let $W_y$ be BFT's minimum surviving count in $[0,y]$ at cutoff $w_1=\sqrt{y/\log y}$, and set
$$
 \omega=\liminf_{y\to\infty}\frac{W_y\log y}{y}.
$$
One may take integer $y$. Their equation (1.12) gives $0\le\omega\le1$; a strictly positive lower bound for $\omega$ is open. With this additional parameter the relation sharpens to
$$
 \max\left(\frac{1}{1+e^{-\omega/2}},\ \frac2b-1\right)\le d\le\frac1b. \tag{2}
$$
At $\omega=0$ the extra term equals $1/2$. At $\omega>0$ it supplies a new conditional lower bound for $d$. BFT already derived the corresponding conditional upper bound $b\le1+e^{-\omega/2}$ from the same progression sieve; (2) records what the surviving sites also imply for the full-period empty probability. [BFT, equation (1.12), §2.3 and Theorem 2.2](https://doi.org/10.1007/s00222-023-01199-0)

To prove the extra term, assume $\omega>0$, put $y=X-1$, and fix $1/2<a<(1+e^{-\omega/2})^{-1}$. With $z=\lfloor X^a\rfloor$, BFT's explicit progression inequality in §2.3 gives, for every assignment through $z$,
$$
 S_z\ge W_y-\sum_{w_1<p\le z}\frac{2y/p}{\log(2y/p)}.
$$
By the prime number theorem and partial summation, the sum on the right is
$$
 \frac{2y}{\log y}\left(\int_{1/2}^{a}\frac{ds}{s(1-s)}+o(1)\right)
 =\frac{y}{\log y}\left(2\log\frac{a}{1-a}+o(1)\right).
$$
The endpoints differ from the displayed powers by $o(1)$ after taking logarithms and dividing by $\log y$. Because $2\log(a/(1-a))<\omega$, the residual size is uniformly $\gg_a X/\log X$, with a constant that may depend on the margin. The later row cap is $\ll_a X^{1-a}/\log X$, and $\log(1/a)<1$. Applying the independent-hit upper bound gives $F_X\le \exp(-c_a X^a)$ for all large $X$. Taking $a$ up to the stated endpoint proves (2). The unconditional $W_y\gg y\log\log y/(\log y)^2$ has normalized lower coefficient tending to zero. It supplies the logarithmic estimate above without a further positive improvement in (1)'s power from this calculation.
