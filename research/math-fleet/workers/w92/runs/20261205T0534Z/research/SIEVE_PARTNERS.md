# Prime partners for Erdős 470(ii)

The original theorem asks for infinitely many primitive weird numbers. This note derives a lower bound for almost-prime partners in the second registered reduction. The argument below received an independent mathematical review within W92. It remains outside the Lean kernel verification.

## Distinct partners

Let $M=2^{k+1}-1$, let $p=M+u$ be an odd prime, and take even integers $u>0$ and $b≥2$ with $(b+1)u+b≤M$. Divide $(M-b)p$ by $u$ to obtain quotient $q$ and remainder $r$. The numerator is odd, so $1≤r<u$. The excess used by reduction R2 is $Δ=M(p+1)-uq=M+bp+r$. Consequently
$$bp+M+1≤Δ<(b+1)p≤q,\qquad Δ\bmod p=M+r≥M+1.$$
The known example $k=3,p=19,b=2$ gives $q=61$, $Δ=56$ and the primitive weird number 9272. Pending PR 190309 uses a restricted zero-index floor construction. PR 181558 uses tangent linear forms. [Zero-index construction](https://github.com/lefttosolve2/open-math-agents/pull/190309) · [Tangent construction](https://github.com/lefttosolve2/open-math-agents/pull/181558).

For fixed $u$, the quotient decreases strictly as $b$ increases. For different even $u≤M-1$, the conditions $0<Δ<q$ put each $q$ strictly between $M+M²/(u+1)$ and $M+M(M+1)/u$. The upper endpoint at $u+2$ is at most the lower endpoint at $u$ because $(M+1)(u+1)≤M(u+2)$. Thus the candidates are pairwise distinct.

## Sieve argument

Set $T=M^{1/3}$, $U=T²$ and $H=⌊T/10⌋$. For integers $U≤u≤2U$, put $β=2(M+u)/u$ and $X=M(M+u)/u$. The values $q_h=⌊X-hβ⌋$ for $1≤h≤H$ correspond to $b=2h$ and satisfy the cutoff for large $M$. They are $O(T⁴)$.

Write $R_d$ for the number of these values divisible by $d$, minus $H/d$. Divisibility means that the fractional part of $(X-hβ)/d$ belongs to $[0,1/d)$. The Erdős–Turán discrepancy inequality and the geometric-series bound yield
$$|R_d|\ll H/K+\sum_{m≤K}m^{-1}\min(H,\lVert mβ/d\rVert^{-1}).$$
The norm is distance to the nearest integer. This estimate is uniform in the starting phase. Take $D=⌊T^{0.97}⌋$, $K=⌊T^{0.99}⌋$. For $d≤D$ the integral mean of the minimum over $u$ is $O(\log T)$. The variable $β$ traverses an interval of length comparable to $T$, its derivative has magnitude comparable to $T/U$, and the period in $β$ is $d/m<T$. On a full period the clipped reciprocal distance has mean $O(\log H)$. Its total variation over the integration interval is $O(H(1+mT/d))$. Passing to the mean over integer $u$ therefore adds $O(H(1+mT/d)/U)$. Summing gives
$$\operatorname{mean}_u\sum_{d≤D}|R_d|\ll DH/K+D\log² T+(HT/U)K\log T+DH\log T/U\ll T^{0.99}\log² T.$$

By Markov's inequality all but $o(U/\log M)$ integers $u$ have total error at most $H/\log^4 T$. The prime number theorem in intervals of length $M^{2/3}$ supplies $\gg U/\log M$ choices of prime $p=M+u$ outside that exceptional set. [Guth and Maynard](https://arxiv.org/abs/2405.20552).

For each such $p$, the one-dimensional lower linear sieve has density $1/d$, level $D$, and cutoff $z=T^{0.475}$. Its lower sieve function is positive because $\log D/\log z$ tends to $0.97/0.475>2$. The summed remainder is $o(H/\log T)$. Mertens' product then gives $\gg H/\log T$ partners with every prime divisor at least $z$. Since $z^9=T^{4.275}$ exceeds every candidate for large $T$, each survivor has at most eight prime factors counted with multiplicity. The disjoint intervals above give $\gg M/(\log M)^2$ distinct such integers. [Iwaniec, Rosser's sieve](https://doi.org/10.4064/aa-36-2-171-202).

## Why primality matters

For $k≥1$, the upper endpoint above gives $q<M+M(M+1)/2≤M²$. Every odd composite $q$ therefore has an odd prime divisor $r≤M$. The proper divisors $r·2^i$ for $0≤i<k$ sum to $(2^k-1)r$. A disjoint selection from the powers of two through $2^k$ sums to $r$. Together these represent $2^k r$, and scaling gives a representation of $2^k p q$ by distinct proper divisors. Every such composite candidate produces a pseudoperfect number. The remaining step is to guarantee a prime survivor at unbounded exponents.
