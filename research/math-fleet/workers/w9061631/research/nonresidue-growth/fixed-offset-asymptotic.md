# The exceptional set for the single fixed offset 19

Write $p=20n-19$, put $x=4n$, and restrict $p$ modulo 19 to the seven residues $1,2,7,8,10,11,12$. Let $E(X)$ count positive $n\le X$ for which no two positive divisors $u,v$ of $x$ satisfy either $19\mid u+v$ or $19\mid u+pv$. Then
$$
E(X)=K_C\frac{X}{(\log X)^{5/6}}+O\!\left(\frac{X}{(\log X)^{8/9}}\right),
\quad
K_C=\frac{1}{\Gamma(1/6)}\lim_{s\downarrow1}\zeta(s)^{-1/6}
\prod_{q\bmod19\in C}(1-q^{-s})^{-1}>0,
$$
where the product is over primes and $C=\{1,7,11\}$ is the subgroup of cube roots of unity. This is an integer counting theorem for one fixed first denominator. Primality of $p$, the other 24 bitmap conditions and the search over other $x$ do not enter its population.

## Lower inclusion

If every prime dividing $n$ belongs to these three residue classes, every divisor of $n$ lies in $C$ modulo 19. Every divisor of $4n$ consequently belongs to $C\cup2C\cup4C$. These are the first three cosets in the quotient group of order six. Their negatives are the other three cosets. Multiplication by $p\equiv n\pmod{19}$ preserves the first three. Neither of the two divisibility tests can hold. This cubic multiplicative semigroup lies inside the seven chosen rows.

## Upper inclusion outside the cubic semigroup

If $x=4n$ fails, the twelve divisors constructed from any $d\mid n$ and its complement force the seven-row divisor conditions in OffsetNineteen.lean. The sharp factor theorem bounds by six the number of prime factors of $n$, counted with multiplicity, whose residues are outside $C$. If there is any such prime $a$, then no prime $c\equiv7,11\pmod{19}$ divides $n$. Otherwise $c$ and $a$ are distinct, their product divides $n$, and the explicit MixedCubicDivisor construction supplies two divisors of $4ca$ with sum divisible by 19. Every non-cubic exception therefore has at most six prime factors, with repetitions, outside residue 1.

## Counting

The primes in $C$ fill three of the eighteen reduced classes modulo 19. Chang and Martin's fixed-modulus multiplicative-set asymptotic, Theorem 3.4, gives the cubic semigroup count $K_C X/(\log X)^{5/6}+O(X/(\log X)^{11/6})$. [Chang and Martin, The smallest invariant factor of the multiplicative group, Theorem 3.4](https://arxiv.org/abs/1908.00035)

For the other integers let $f$ be completely multiplicative, with $f(q)=1$ on primes $q\equiv1\pmod{19}$ and $f(q)=1/17$ on the other primes. If there are at most six prime factors outside the first class then $1\le17^6 f(n)$. The prime mean of $f$ is $(1+17/17)/18=1/9$, by the prime number theorem in the fixed reduced classes. The isolated prime 19 changes only the Euler-product constant. The mean-value theorem of Wirsing applies since $0<f\le1$, the weighted prime sum has this positive mean and the prime-power tail converges. Mertens' theorem in these residue classes gives an Euler product of order $(\log X)^{1/9}$. Hence $\sum_{n\le X}f(n)\ll X/(\log X)^{8/9}$. This error is $o(X/(\log X)^{5/6})$. [Wirsing's mean-value theorem](https://encyclopediaofmath.org/wiki/Wirsing_theorems)

The file FixedCubicStructure.lean formalizes both arithmetic inclusions. The analytic estimates above use the cited published results. The separate Node program enumerates *all* positive divisor residues for each $n$ in its finite range by prime factorization. At $X=10^6$ it finds 19,260 cubic-semigroup integers and 54,008 further fixed-offset exceptions in the seven rows. The asymptotic permits a slow approach to its leading term.
