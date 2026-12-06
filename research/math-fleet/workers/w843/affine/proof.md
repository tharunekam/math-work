# Affine prime windows with exceptional small primes

For fixed positive $M$, define the exceptional primes at a center $s$ by

$$
E_M(x,s)=\{p\le x:p\text{ is prime},\;Mp\le x,\;p\nmid s\}.
$$

Write $P_x=\prod_{p\le x}p$, $k=|E_M(x,s)|$, and let $\pi(x)$ count primes at most $x$. For every fixed $M\ge1$ and $\varepsilon>0$, all sufficiently large $x$ have the property that every center satisfying

$$
k\log\log x\le \min(1,\varepsilon/6)\log x
$$

admits a positive integer $n\le x^{1+\varepsilon}$ with $\gcd(s+n,P_x)=1$. The threshold in $x$ is uniform over all centers. The exact statement is `Fleet687.AffineGrowing.near_linear_sparse_exceptions`.

## Transport along an affine progression

Take $B\ge1$ with $\gcd(B,s)=1$. Let $D$ be the product of all primes at most $x$ which do not divide $B$. The Chinese remainder theorem gives an integer $u\ge0$ with $B^2u\equiv1\pmod D$. Put $t=sBu$. Any prime dividing $s$ or $B$ divides $t$.

Suppose $t+q$ is coprime to $P_x$. A prime $p\le x$ dividing $B$ cannot divide $s+Bq$, since that would force $p\mid s$. For each other prime $p\le x$,

$$
B(t+q)\equiv s+Bq\pmod p.
$$

Therefore $s+Bq$ also survives. Taking $B=\prod_{p\in E_M(x,s)}p$ absorbs all the missing small primes. This multiplier is minimal in divisibility order and equals $P/\gcd(P,s)$, for $P=P_{\lfloor x/M\rfloor}$.

## Charging the remaining exceptions

The canonical reduction supplies three ingredients. Its theorem `thin_wheel` gives $W>0$ with $128(M+3)\varphi(W)<W$. Its theorem `scale_count` gives $W\pi(x)\le64\pi(Wx)$ for large $x$. Its theorem `test_capacity` bounds the number of primes $x<q\le Wx$ hit by one bad class modulo $p$, after separating the unit residues modulo $W$, by

$$
\varphi(W)\left(\left\lfloor\frac{Wx-x-1}{Wp}\right\rfloor+1\right)
$$

whenever $p\nmid W$. These statements are in the immutable upstream reduction. [Canonical source](https://github.com/lefttosolve2/open-math-agents/blob/fe8dd167de8c2767574c57564860ffd2dc40dea3/reductions/Erdos687.erdos_687.parts.iii.R3.H2.R2.lean)

For primes with $Mp>x$, the displayed quantity is at most $\varphi(W)(M+1)$ per prime. A small exceptional prime contributes at most $\varphi(W)(\lfloor x/p\rfloor+1)$. Suppose the small exceptions are larger than $W$ and their weights $\lfloor x/p\rfloor+1$ sum to at most $\pi(x)$. If every tested prime were hit, adding these capacities would give

$$
\pi(Wx)\le \pi(x)\bigl(1+\varphi(W)(M+2)\bigr),
$$

contradicting the choice of $W$ and the prime-count comparison. This argument chooses $W$ before the exceptional count $k$.

Take an integer threshold $T\ge W$ and absorb into $B$ only the exceptional primes at most $T$. Then $B\le T^k$. Each exceptional prime of the lifted center $t$ belongs to the original exceptional set and exceeds $T$. Thus $k(\lfloor x/T\rfloor+1)\le\pi(x)$ suffices for a survivor within $T^kWx$.

## Choosing the threshold

Set $L=\log x$ and $T=\lceil8kL\rceil+W+1$. The elementary Chebyshev estimate $x\le4\pi(x)L$ gives $2kx\le T\pi(x)$. For large $x$, $8L^2\le x$, so $2L\le\pi(x)$. The hypothesis on $k\log L$ gives $k\le L$ once $\log L\ge1$. Consequently $2k\le\pi(x)$, and the two inequalities together imply

$$
k\bigl(\lfloor x/T\rfloor+1\bigr)\le\pi(x).
$$

For large $x$, $W+2\le L$ and $L\ge10$, so $T\le 8L^2+L\le L^3$. It follows that

$$
k\log T\le3k\log L\le(\varepsilon/2)L.
$$

Both $T^k$ and the fixed $W$ are therefore at most $x^{\varepsilon/2}$ for sufficiently large $x$. The finite survivor distance $T^kWx$ is at most $x^{1+\varepsilon}$.

## Canonical residual and verification

For a covered interval of length $\lceil x^{1+\varepsilon}\rceil$, apply the estimate with exponent $\varepsilon/2$ to each center having a right-hand reserve of $\lceil x^{1+\varepsilon/2}\rceil$. Every such center must exceed the corresponding logarithmic exception allowance. The declaration `canonical_residual_iff_growing` proves equivalence with the original R3.H2 after restricting to intervals with that property. Existence of a survivor for those remaining intervals is open.

The worker archive includes the exact-source checker, independent integer models, and the verified canonical ancestor identifiers. At 03:49 UTC on December 6, 2026, Linux run 47605177982 and Windows run 47605178021 were waiting for runners. The underlying independent tests include 295,971 residue-class capacities, 85,041 integer threshold budgets and 332,878 bounds on the small-prime multiplier. The kernel reports are tracked separately.

An independent source review at commit `0b4559e31401b95cda4902abafcedd5897164177` checked the logarithmic budget, the fixed-wheel factor, the gap contraposition, and the argument order of the pinned logarithm, ceiling and little-o lemmas.
