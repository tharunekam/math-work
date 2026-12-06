# From interval-sieve density to the unrestricted signed Jacobsthal function

Banks, Ford and Tao (BFT) define $W_y$ as the least number of integers in $[0,y]$ escaping one chosen residue at every prime through $z=(y/\log y)^{1/2}$. Their Section 2.3 uses the survivors at this cutoff to control the maximal **primorial** gap. The following deduction gives the same power exponent for the **unrestricted** signed function $h(k)$ of Erdős 970. The estimate for the additional large divisor primes uses the same one-dimensional progression sieve as OpenAI's 2026 quadratic Jacobsthal theorem. The estimates below are written mathematics. The adjacent PackedCompression.lean has a distinct, finite native verification target.

Sources: William Banks, Kevin Ford and Terence Tao, *Large prime gaps and probabilistic models*, Section 2.3, https://www.ford126.web.illinois.edu/wwwpapers/gaps-model.pdf ; OpenAI, *A quadratic bound for Jacobsthal's function*, Theorems 1.1–1.2 and Lemma 2.3, https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb .

## Arbitrary signed intervals

Write $L=\log y$, $L_2=\log L$. For a fixed positive integer $n$ with at most $k$ distinct prime divisors and an arbitrary integer $t$, encode divisibility of $t+i$ by a prime $p\mid n$ as the forbidden class $-t\bmod p$ on $0\le i\le y$. Fill all unused rows through $w$ arbitrarily. For $z<w<y$, BFT Section 2.3 gives at least
$$
 W_y-\sum_{z<p\le w}\frac{2y/p}{\log(2y/p)}
$$
survivors. Each further divisor prime $q>w$ has a single row on these survivors. Write its indices as $i=r+qj$. Their $j$-interval has at most $y/w+1$ sites, and excludes one residue for every prime through $z$ since $q$ is coprime to all such primes. For $w\ge z$ and $w=y^{\beta+o(1)}$ with $1/2\le\beta<1$ fixed, eventually $z>\sqrt{y/w+1}$. The ordinary upper-bound sieve applied uniformly to this interval (or to an enclosing interval of $\lceil y/w\rceil+1$ sites) gives $O((y/w)/\log(y/w))$ per divisor. The bound also applies if $q>y$.

Whenever $k\le Cw/\log w$, the combined additional cost is $O_{\beta,C}(y/L^2)$. An eventual strictly positive remainder therefore implies $h(k)\le y+1$ on the original signed definition. This uses no density assumption on the unused rows or ordering assumption on the divisor primes.

## Positive relative density

Let $\alpha_-$ and $\alpha_+$ denote the lower and upper limits of $W_y/(y/\log y)$ over integer $y$. Let $B_-$ and $B_+$ denote the lower and upper limits of $\log h(k)/\log k$. Then
$$
 B_+\le 1+e^{-\alpha_-/2},\qquad B_-\le 1+e^{-\alpha_+/2}.
$$
For fixed $1/2<\beta<1$ put $w=y^\beta$. Partial summation with the PNT gives a band cost of
$$
 (2+o(1))\frac{y}{L}\int_{1/2}^{\beta}\frac{du}{u(1-u)}
 =\bigl(2\log(\beta/(1-\beta))+o(1)\bigr)y/L.
$$
Any $\alpha>2\log(\beta/(1-\beta))$ suffices if $W_y\ge\alpha y/L$. For an eventual density bound choose $y=\lceil(k\log k)^{1/\beta}\rceil$ for every $k$; the large-prime count condition holds uniformly. For a subsequential density bound take such $y$ and $k=\lfloor w/\log w\rfloor$. Thus $B_+$ or $B_-$ is at most $1/\beta$ respectively. Let $\beta$ approach $1/(1+e^{-\alpha_\pm/2})$ from below. A zero density parameter gives the known upper bound $B_\pm\le2$. No positive numerical value of $\alpha_-$ is assumed to have been established. BFT Theorem 2.2 explains its connection with exceptional real zeros.

## The logarithmic scale at the sieve boundary

Suppose, conditionally, that
$$
 W_y\ge (A-o(1))\frac{y\log\log y}{(\log y)^2}
$$
for some fixed $A>0$ and all sufficiently large $y$. Then for each fixed $\varepsilon>0$,
$$
 h(k)\ll_{\varepsilon,A} k^2(\log k)^{3-A/4+\varepsilon}.
$$
Take $w=zL^\delta$ with $0<\delta<A/8$. Here $\log(2y/p)=(1/2+o(1))L$ throughout the band. Mertens' reciprocal-prime estimate with error $O(1/\log z)$ (or its PNT refinement) gives
$$
 \sum_{z<p\le w}p^{-1}=(2\delta+o(1))L_2/L.
$$
The BFT band cost is consequently $(8\delta+o(1))yL_2/L^2$. The extra divisor primes contribute only $O(y/L^2)$. Taking $y$ to be a suitable constant multiple of $k^2(\log k)^{3-2\delta}$ guarantees $k\le Cw/\log w$; then choose $\delta$ sufficiently close to $A/8$. An analogous subsequential implication follows with $k=\lfloor w/\log w\rfloor$. The classical coefficient $4$ at this normalization reproduces the $k^2(\log k)^{2+o(1)}$ scale. This conditional conversion neither improves the unconditional signed bound already known nor supplies an exact order for Erdős 687(i).

Conversely, if $h(k)\ge k^2/(\log k)^{\sigma+o(1)}$ infinitely often with fixed $\sigma\ge0$, use an actual avoiding interval of length $h(k)-1$ and $y=h(k)-2$. With $w\asymp k\log k$, the known $h(k)\ll k^2$ and the stated lower bound put $z\le w\le zL^{(\sigma+3)/2+o(1)}$. The same band and tail bounds force
$$
 W_y\le(4(\sigma+3)+o(1))\,yL_2/L^2
$$
along those $y$. This gives a necessary small-survivor condition on any near-quadratic unrestricted extremal sequence. It gives no implication to the existence of exceptional zeros.


## An unconditional constraint on primes used in a long cover

Assume $y\to\infty$, $y\ge k^2/(\log k)^{\sigma+o(1)}$ for some fixed $\sigma\ge0$, and an interval of $y+1$ sites is fully covered by at most $k$ distinct prime rows. The signed-modulus and freely assigned versions agree by the Chinese remainder theorem. The known quadratic estimate gives $y\ll k^2$. Write $w=k\log k$ and retain $z=\sqrt{y/\log y}$. Let $P$ be **any** chosen covering subfamily of at most $k$ rows. Then
$$
 \sum_{\substack{p\in P\\z<p\le w}}\frac1p
 \ge(1-o(1))\frac{\log\log y}{\log y},\qquad
 |P\cap(z,w]|\ge\frac{\sqrt y}{(\log y)^{1+o(1)}}.
$$
The same two bounds hold if we count only the rows that hit at least one of the survivors of the initial cutoff sieve.

To see this, first fill all unspecified rows through $z$. Inequality (1.12) of Banks–Ford–Tao, attributed there to Iwaniec's linear sieve, leaves at least $(4-o(1))yL_2/L^2$ sites in every assignment. No survivor can be covered by an original small row. Primes of $P$ beyond $w$ remove only $O(y/L^2)$ sites in total by the quotient-sieve argument above. For $z<p\le w$, the pointwise BFT progression capacity is at most $(4+o(1))y/(pL)$ uniformly, since $\log p=L/2+O_\sigma(L_2)+o(L_2)$. Add only the rows which hit the old survivors and compare with the required survivor count. This proves the reciprocal mass bound, without any supposition on the phases or on a distribution of gaps.

For every fixed $\eta\in(0,1/2)$, put $v=zL^{1/2-\eta}$. The reciprocal sum of **all** primes in $(z,v]$ is $(1-2\eta+o(1))L_2/L$ by Mertens' estimate, and $v<w$ eventually. The covering rows in $(v,w]$ must therefore contribute at least $(2\eta-o(1))L_2/L$. As each term is at most $1/v$, they number at least $(2\eta-o(1))\sqrt y\,L_2/L^{1+\eta}$. Since $\eta$ is arbitrary the claimed cardinality follows. Furthermore the full reciprocal stock of $(z,w]$ is at most $(\sigma+3+o(1))L_2/L$. At least $1/(\sigma+3)-o(1)$ of its reciprocal mass is therefore required among the effective covering rows.

For a genuine primorial cover, take $k=\pi(x)$ and use the rows through $x$. The same conclusion applies to any subcover; alternatively use $w=x$ directly since $x\sim k\log k$. It records a required population of effective primes in the critical band in every hypothetical near-quadratic maximal cover. It places no restriction on such a sequence if the actual maxima are much smaller. These are paper deductions from the cited published bounds.
