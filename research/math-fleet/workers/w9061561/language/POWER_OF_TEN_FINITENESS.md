# Finiteness for power-of-ten output indices in A087597

Let $T(n)=n(n+1)/2$, and let $D$ concatenate the absolute differences of adjacent decimal digits, dropping leading zeros. There are only finitely many triangular integers $m$ such that $D(m)=T(10^k)$ for some integer $k\ge0$. The assertion includes all input lengths. It is an ordinary proof using Diophantine approximation. The argument supplies no upper bound for the last possible exponent. The companion [finite certificate](power-of-ten-preimages.js) excludes every $2\le k<85871610170940968656306930681776000$ by a different argument.

## Decimal form

For $k\ge2$, the output digits are a five and $k-1$ zeros, twice. Each decimal digit has a unique partner at distance five. Thus the input starts with $h\ge1$ copies of a nonzero digit $b$, followed by $k$ copies of its partner $c$ and $k$ copies of $b$. This accounts for all the initial zero differences. The last two digits of $m$ are both $b$. Requiring $8m+1$ to be a square modulo 25 leaves precisely $b\in\{1,5,6\}$.

Write $m=T(i)$, $z=3(2i+1)$, $X=10^k$, $Y=10^{2k+h}$, and $e=c-b$. Summing the three blocks gives

$$
 z^2=8bY+8e(X^2-X)+9-8b. \tag{1}
$$

In particular $z$ is prime to 10, since it is odd and the three possible constant terms are $1,-31,-39$, all units modulo 5.

## Relative growth of the two exponents

For every $\eta>0$, only finitely many of these pairs can satisfy $h>(2+\eta)k$. To see this, fix $b$ and the parity $s$ of $h$, and put $Q=10^{k+\lfloor h/2\rfloor}$ and $\alpha=\sqrt{8b\,10^s}$. Dividing the difference of squares in (1) by $Q^2(\alpha+z/Q)$ gives, with an absolute constant $C$,

$$
 0<|\alpha-z/Q|\le C\,10^{-h}.
$$

The strict inequality follows since $8e(X^2-X)+9-8b$ is odd. For the indicated range of $h$, choose $\epsilon>0$ with $1+\epsilon<(2+\eta)/(2+\eta/2)$. Then $10^{-h}<Q^{-1-\epsilon}$. For irrational $\alpha$, Ridout's theorem for denominators supported on the primes 2 and 5 allows only finitely many reduced fractions with this approximation, after decreasing $\epsilon$ to absorb $C$. The fraction $z/Q$ is reduced. For rational $\alpha$ the only case is $b=5,s=1$, giving $\alpha=20$ and the elementary lower bound $1/Q$. Each fixed $Q$ permits finitely many $k,h$. This proves the growth assertion. It also precludes infinitely many inputs for any bounded set of $k$. The fleet's earlier [growth analysis](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/growth/SMALL_VALUES.md) uses the same restricted-denominator principle.

## A polynomial on an infinite subsequence

Suppose infinitely many inputs remained. Pass to a sequence with a fixed $b$ and $k\to\infty$. The last section gives $h=O(k)$ and $\limsup h/k\le2$. Work at the 5-adic place of $\mathbf Q$. Each of $1,-31,-39$ is a nonzero square modulo 5. Hensel lifting therefore gives a convergent square-root series near $(0,0)$ for

$$
 f(X,Y)^2=9-8b+8e(X^2-X)+8bY.
$$

The coefficients are algebraic and at the indicated inputs $f(X,Y)=\pm z\in\mathbf Z$. Apply Corvaja and Zannier, Theorem 1, with $S=\{\infty,2,5\}$. The coordinates and their inverses are $S$-units. Their summed logarithmic heights are $(3k+h)\log 10=O(k)$, and the negative logarithm of their largest 5-adic norm is $k\log 5$. The value has zero height outside $S$. Its logarithmic height is $O(k+h)$, while the projective height of $(X:Y)$ equals $(k+h)\log 10$. Thus all four height conditions hold.

The theorem supplies finitely many cosets of connected algebraic subgroups of the two-dimensional torus. On each coset the series restricts to a polynomial $P\in\mathbf Q[X,Y]$. Choose one coset containing infinitely many of the sequence. Taking 5-adic limits yields $P(0,0)^2=9-8b$. The cases $b=5,6$ give negative rational numbers and are excluded.

## Excluding the last digit

For $b=1$, the polynomial under the square root is $1-40X+40X^2+8Y$. A two-dimensional coset is the whole torus, where the square identity would hold as a polynomial identity. The degree in $Y$ is one, which rules this out. A zero-dimensional coset contains just one point.

A one-dimensional torus coset satisfies a nontrivial monomial equation $X^rY^s=\lambda$ with integral exponents. Comparing with an actual point on the coset shows that the pairs $(k,2k+h)$ lie on an affine integer line. Write its points as $(k_0,\ell_0)+n(u,v)$ with $u>0$. Along an unbounded subsequence $n\to\infty$. Set $a=10^{k_0}$, $d=10^{\ell_0}$, and $t=10^n$. Since $h\ge1$ and $\limsup h/k\le2$, we have $2u\le v\le4u$. The polynomial $G(t)=P(at^u,dt^v)$ satisfies the following identity at infinitely many values and hence identically.

$$
 G(t)^2=1-40at^u+40a^2t^{2u}+8dt^v. \tag{2}
$$

Normalize $G(0)=1$ by changing its sign if necessary.

* If $v=2u$, comparison of coefficients through degree $u$ gives $G=1-20at^u$. The degree $2u$ coefficient forces $d=45a^2$. But $d/a^2=Y/X^2=10^h$, which is never 45.
* If $2u<v<4u$, the degree of $G$ is strictly below $2u$. Comparison below $2u$ gives $G=1-20at^u$, whose square has coefficient $400a^2$ at $2u$ instead of $40a^2$.
* If $v=4u$, comparison through degree $2u$ forces $G=1-20at^u-180a^2t^{2u}$. Its square has nonzero coefficient $7200a^3$ at $3u$, although (2) has none.

This exhausts the cosets. Each triple $(b,k,h)$ determines a single input, proving finiteness for $k\ge2$. For the two omitted exponents, the earlier [all-length W125 census](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/census/inverse/positive-hits.csv) gives the four inputs $10,21,45,78$ when $k=0$, and none when $k=1$. The registered A087597 conjecture concerns all triangular outputs and remains open.

## References

* D. Ridout, *Rational approximations to algebraic numbers*, Mathematika 4 (1957), 125–131. [Original paper](https://doi.org/10.1112/S0025579300001182)
* P. Corvaja and U. Zannier, *S-unit points on analytic hypersurfaces*, Annales scientifiques de l'École Normale Supérieure 38 (2005), 76–92, Theorem 1, p. 78. [Full paper](https://www.numdam.org/item/10.1016/j.ansens.2004.09.003.pdf)
