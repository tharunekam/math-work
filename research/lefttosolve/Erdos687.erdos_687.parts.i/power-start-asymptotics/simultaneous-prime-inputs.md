# Prime inputs with simultaneous composite intervals at polynomial values

Let $P_1,\ldots,P_J\in\mathbb Z[T]$ be a fixed nonempty finite family of polynomials of degree at least two and positive leading coefficient. Fix a reduced residue class $\alpha\bmod M$, and write

$$G(X)=\frac{\log X\,\log_2 X\,\log_4 X}{(\log_3 X)^2}.$$

For every $\epsilon>0$ there is a $c=c(\epsilon,P_1,\ldots,P_J,M)>0$ such that, for all sufficiently large $X$, at least $X^{1-\epsilon}$ primes $s\in[X/2,X]$ satisfy $s\equiv\alpha\bmod M$ and

$$P_i(s)+t\text{ is composite whenever }1\le i\le J,\quad t\in\mathbb Z,\quad |t|\le cG(X).$$

These are ordinary consecutive integers around every polynomial value, simultaneously at the same prime input. The two-sided distance from $P_i(s)$ to the nearest prime has the displayed lower bound. The scale is also comparable with $G(P_i(s))$, with fixed constants depending on the degrees. This paper deduction uses two published analytic inputs and the elementary repair-prime lemma in the accompanying note. The stronger denominator $\log_3 X$ for an individual prime power inside a prime gap was proved by Maier and Rassias. We make no priority claim for the polynomial extension.

## A common residue choice through the sieve cutoff

It suffices to consider $0<\epsilon<1$. Fix a small constant $b_0>0$ with $b_0<1/4$ and $b_0<\epsilon/2$. Use the published progression estimate of Alford, Granville and Pomerance with variable $X$ and accuracy $1/10$. Taking, for instance, their density exponent $A=3$ and a sufficiently small fixed $\delta>0$, their Theorem 2.1 gives a set of at most $K$ exceptional integers, each exceeding $\log X$. For all large $X$ and every reduced class modulo $D$ with $1<D\le X^{b_0}$ having no exceptional divisor, it gives simultaneously

$$\left|\sum_{p\le Z,\ p\equiv a\bmod D}\log p-\frac Z{\varphi(D)}\right|
\le\frac{Z}{10\varphi(D)},\qquad Z=X,\ X/2.$$

Indeed $D$ is below both $X^{1/A-\delta}$ and $Z/X^{1-1/A+\delta}$ for these two endpoints. The exceptional list is independent of the residue class and modulus. [Alford, Granville and Pomerance, *There are infinitely many Carmichael numbers*, Annals of Mathematics 140 (1994), Theorem 2.1](https://math.dartmouth.edu/~carlp/PDF/paper95.pdf).

Choose a fixed positive representative $a$ of $\alpha\bmod M$ and a fixed positive integer $b$ with $h_i=P_i(b)-P_i(a)\ne0$ for every $i$. Put in a forbidden set $E$ the prime divisors of $a$. For every exceptional integer having a prime factor outside $M$, put one such prime in $E$. Any remaining exceptional integer has all its primes dividing $M$ and exceeds $M$ for large $X$. It cannot divide a modulus whose valuations at the primes dividing $M$ equal those in $M$. Thus $|E|\le K+\omega(a)$ and $E$ is disjoint from the primes of $M$.

At a smaller scale $x=\eta\log X$ with fixed $\eta>0$ to be chosen, set
$$z=x^{c_1\log_3 x/\log_2 x},\qquad y=c_2x\log x\,\log_3 x/(\log_2 x)^2.$$
For all primes outside $E$ through $\log x$ and in $(z,x/4]$, prescribe $s\equiv a$. On primes outside $E$ in $(\log x,z]$ prescribe $s\equiv b$. These classes are units because the fixed divisors of $a$ belong to $E$, and the middle primes eventually exceed $b$. They respect the prescribed progression at every prime of $M$.

For a given $i$ and an offset $|t|\le y$ put $u=t+P_i(a)$. If $u=0$, any prescribed small prime covers the site. First discard as exceptions every $u\ne0$ divisible by an omitted zero-class prime in $(z,x/4]$, costing $O_K(y/z+1)$. Among the remaining uncovered $u$, either $|u|$ is $z$-smooth or $|u|=m\ell$, with $\ell>x/4$ a prime and $m<\log x$. Indeed any prime above $z$ dividing the absolute value must exceed $x/4$. The bound on $y$ gives $4(y+|P_i(a)|)/x<\log x$ for large $x$. Every prime of $m$ belongs to $E$, since every other prime through $\log x$ had its zero class removed. Choosing $c_1$ sufficiently small gives $O(y/\log^5 y)$ smooths on each sign, as in [Ford, Heath-Brown and Konyagin, Lemma 2.1](https://arxiv.org/abs/1411.6543).

For a fixed $m$ and sign, the prime $\ell\le(y+|P_i(a)|)/m$ avoids one additional class modulo every middle prime outside $E$, because $\pm m\ell+h_i$ avoids zero. This class is nonzero, since the middle primes exceed $|h_i|$ and $m$. Apply the two-residue upper sieve from the accompanying polynomial-start note on this shorter interval. Its length is at least $x^{1-o(1)}$, uniformly for $m<\log x$, so its ordinary prime factor is $O(1/\log x)$. The middle-prime product is $O_K(\log_2 x/\log z)$; deleting a bounded number of its factors changes it by a bounded multiplier. Thus the survivor count for this $m$ and sign is $O_{K,P_i}((x/\log x)/m)$, including the sieve remainder, since the latter is bounded by the square root of the interval length times a fixed power of its logarithm. Finally $\sum_{m:\,p\mid m\Rightarrow p\in E}1/m=\prod_{p\in E}(1-1/p)^{-1}\le2^{|E|}$. The complete residual count across all $J$ polynomials and both signs is $O_{P_1,\ldots,P_J,M,K}(x/\log x)$.

## Unit roots of both signs and completion

For each remaining pair $(i,t)$ with $t\ne-P_i(0)$, apply the uniform fresh-root argument of [the companion note](general-polynomial.md) to $Q=P_i+t$. In addition to the already used labels and primes through $x$, prohibit $E$ and the prime divisors of the nonzero integer $P_i(0)+t$. This adds $O_K(\log x)$ exclusions to the budget for this individual search. Every resulting root $v$ modulo the fresh prime $q$ is nonzero, since otherwise $q$ divides $P_i(0)+t$. The absolute values $|t|\le y=x^{1+o(1)}$ give polynomial-size repair primes uniformly.

Here is the minor adjustment to the product proof for negative shifts. For a squarefree $Q$ choose $b_t$ polynomial in $x$, sufficiently large that $P_i(v)+t\ge c_i v^d$ for every $v\ge b_t$, where $d=\deg P_i$. For example a sufficiently large fixed multiple of $1+|t|$ works. With $c=Q(b_t)\ge1$ and $D_t=|\operatorname{lc}(Q)\operatorname{disc}(Q)|$, the auxiliary polynomial $Q(b_t+c^2D_t j)/c$ is still $1\bmod cD_t$, grows at least as a fixed positive multiple of $j^d$, and has polynomial-size values on $j\le x\log^2 x+1$. The same simple-root count and product comparison supplies a fresh prime. There are finitely many integer shifts of either sign for which $Q$ has multiple roots over $\mathbb Q$, since $P_i'$ is fixed. For each of those take a fixed primitive irreducible nonconstant factor of $Q$ and apply the same argument to that factor.

Let $D$ be the least common multiple of $M$ and all the prescribed prime labels, with their CRT unit assignments. Every label outside $M$ is used with exponent one and none belongs to $E$. The valuations at primes dividing $M$ are unchanged. Therefore no exceptional integer divides $D$. Since there are $O(x/\log x)$ repair labels, all at most polynomial in $x$, and the product of the small labels costs $O(x)$ in the logarithm, one has $\log D\le Cx$ with a fixed $C$. Now choose $\eta$ so that $C\eta<b_0$. The progression estimate at the two endpoints gives
$$\sum_{X/2<s\le X,\ s\equiv a_D\bmod D}\log s
\ \ge\ (9/10-11/20)X/\varphi(D).$$
There are at least $X^{1-\epsilon}$ such prime inputs for large $X$. Every ordinary covered value $P_i(s)+t$ exceeds every repair label, since $s>X/2$ and those labels are polynomial in $\log X$. At the one deferred offset per polynomial, $s$ is a divisor of $P_i(s)-P_i(0)$, and its cofactor exceeds one for large $s$ since $\deg P_i\ge2$. This also explains the exact degree restriction when the prime input is allowed as a repair divisor. Finally $y\gg_{\eta}G(X)$ by substitution, proving the assertion.

One may also obtain a weaker power count directly from Linnik's least-prime theorem, without the exceptional-modulus argument. For an admissible Linnik exponent $L$ and fixed $0<\gamma<1/L$, use the same unit construction and append a prime modulus $Q\asymp X^\gamma$ larger than every repair label. Each of its $\gg Q$ residues in $[Q/2,Q)$ supplies a distinct prime input in $[Q/2,X]$ if $\eta$ is sufficiently small. This yields $\gg X^\gamma$ inputs under that simpler progression estimate. [Xylouris, *On the least prime in an arithmetic progression*, Acta Arithmetica 150 (2011)](https://doi.org/10.4064/aa150-1-4).
