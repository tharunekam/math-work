# A counting bound uniform in the length

Let $E(T)$ be the number of integers $m\le T$ for which some $k>0, n\ge0, n+k\le m$ satisfy $M(m,k)\mid M(n,k)$. Then
$$
                   E(T)\ll T/(\log T)^{1/100}.
$$
All implied constants are absolute. In particular, even after taking the union over both the earlier start and the interval length, the subset with equal LCMs has zero natural density.

## Few short lengths

Write $P(t,k)=\prod_{i=1}^k(t+i)$, $D(t,k)=P(t,k)/M(t,k)$, and $\lambda_k=\operatorname {lcm}(1,\ldots,k)$. The number of entries divisible by a prime power lies between the floor and ceiling of $k$ divided by that power. Summing the excess over one at every nonempty level of a prime valuation shows that $k!/\lambda_k\mid D(t,k)\mid(k-1)!$. Consequently $e_t=D(t,k)/(k!/\lambda_k)$ is a positive integer at most $Q_k=\lambda_k/k$. If $z=M(n,k)/M(m,k)$ is integral, then
$$
      1<P(m,k)/P(n,k)=e_m/(z e_n),\qquad z e_n<e_m\le Q_k.
$$
There are therefore at most $Q_k^2<\exp(2ck)$ possible product ratios, with $c=1.03883$ from the published bound for $\log\lambda_k$.

In one dyadic interval $X\le m\le2X$, let $h=\lfloor(\log X)/100\rfloor$. Fix $2\le k\le h$ and one possible quotient $\alpha^k>1$. For real centers $x=n+(k+1)/2, y=m+(k+1)/2$, put $r=y/x$. Pair positive and negative offsets $d$ up to $(k-1)/2$ around each center. This yields
$$
  1<(\alpha/r)^k=\prod_{d>0}\frac{1-d^2/y^2}{1-d^2/x^2},
  \qquad r<\alpha<e^c<3.
$$
Hence $x>X/3$ and, for $X$ large,
$$
 0<\alpha-r\le r\big[(1-((k-1)/(2x))^2)^{-1/2}-1\big]
       \ll k^2/X^2.
$$
The reduced denominator of $r=(2m+k+1)/(2n+k+1)$ is at most $5X$; two distinct such rationals are separated by at least $1/(25X^2)$. There are $O(1+k^2)$ directions for this quotient in this dyadic interval. At fixed $r>1$, each noncentral paired factor $(1-d^2/(r^2x^2))/(1-d^2/x^2)$ strictly decreases with increasing $x$, so at most one scale realizes the quotient. Length one is impossible. There are at most $O(h^3 e^{2ch})$ relevant triples at all lengths $k\le h$, which is $O(X^{1/10})$.

## Sparse large-prime sites for the other lengths

By Theorem 1 of Baker, Harman and Pintz, applied as in the preceding proof, one-way divisibility implies $k<2m^{0.525}$ for large $m$. Call a site $B\in J$ large here if it has a prime divisor $q>X^{77/100}$. For any two such sites the determinant bound in `STRUCTURED_COFACTORS.md` is $O(X^{1.525})$, less than the product of the two chosen primes. Consequently all these sites, whenever present, are multiples of the same integer $u\ge2$, the numerator of a common reduced term ratio $B/A=u/v$. We next bound $u$ from below uniformly.

Fix any actual term pair $A_0\in I,B_0\in J$ with this ratio. Keep the later entries $B$ not divisible by $u$, with count $s\ge k-\lceil k/u\rceil\ge(u-1)(k-1)/u$. Each prime power of their LCM divides one kept $B$ and some earlier $A$, hence it divides $vB-uA\ne0$. The latter has absolute value at most $(u+v)(k-1)$, because $vB_0-uA_0=0$. The LCM is at most $\exp(c(u+v)(k-1))$. The product of the kept terms divided by their LCM divides $(k-1)!/\lfloor k/u\rfloor!$. Indeed, at every prime-power level $w$ the number of kept multiples is at most $\lceil k/w\rceil-\lfloor k/(uw)\rfloor$, using that multiples of $uw$ are removed even when $u,w$ share a factor. The number of factors in the factorial quotient is at most $s$; each factor is at most $k$. Taking logarithms in the resulting bound for the kept product gives
$$
 \log (m/k)< c(u+v)u/(u-1)\le2c(u+1).
$$
Here $v\le u-1$ and $u\ge2$. The prime-gap bound now implies $u>(0.475\log m-\log 2)/(2c)-1>h$ for sufficiently large $X$. For $k>h$ this forces at most one large site in the fixed prefix $\left(m,m+h\right]$.

## Number of exceptional prefixes

Apply Matomäki and Radziwiłł's Theorem 1 to the bounded multiplicative indicator $f$ of integers having all prime factors at most $X^{77/100}$, with the same $X,h$ and fixed $\delta=51/200$. Its mean on $[X,2X]$ tends to $1-\log(100/77)$. Indeed two prime factors larger than $X^{77/100}$ cannot both divide an integer at most $2X$ for large $X$; summing counts of multiples therefore gives the complementary mean
$$
 \sum_{X^{77/100}<p\le2X}1/p+O(\pi(2X)/X)\longrightarrow\log(100/77).
$$
This uses Mertens' prime reciprocal estimate and the prime number theorem. In exceptional prefixes the smooth count is at least $h-1$. Including the left endpoint as in their theorem only increases it. Since $\log(100/77)>51/200$, the deviation exceeds $\delta+C'\log\log h/\log h$ for all sufficiently large $X$. The published exceptional-set bound is
$$
  O\!\left(X\frac{(\log h)^{1/3}}{h^{\delta/25}}+
                      \frac{X}{(\log X)^{1/50}}\right).
$$
The exponent $\delta/25=51/5000>1/100$ absorbs the $(\log h)^{1/3}$ factor for $h\asymp\log X$. Adding the short lengths proves the asserted dyadic bound. Sum dyadic intervals down to $\sqrt T$, using $O(\sqrt T)$ for smaller starts, to obtain the global estimate. This counts later **starts** admitting an earlier interval of any equal length; it does not bound the number of earlier partners of an exceptional start.

* K. Matomäki and M. Radziwiłł, *Multiplicative functions in short intervals*, Annals of Mathematics 183 (2016), 1015–1056, Theorem 1 on pp. 1015–1016. https://doi.org/10.4007/annals.2016.183.3.6
* J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois J. Math. 6 (1962), 64–94, Theorem 12. https://doi.org/10.1215/ijm/1255631807
* R. C. Baker, G. Harman and J. Pintz, *The difference between consecutive primes, II*, Proc. London Math. Soc. 83 (2001), 532–562, Theorem 1. https://doi.org/10.1112/plms/83.3.532
