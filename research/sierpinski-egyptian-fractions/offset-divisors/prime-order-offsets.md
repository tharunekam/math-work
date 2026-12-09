# Eleven unbounded shifted-divisor criteria

Let $m$ be one of the primes below, let $B=(m+1)/5$, and set $n=(p+m)/(m+1)$. If $p\equiv 1\pmod{278460}$, all eleven shifts are integral. When $m\le 2p$, the choice $x=Bn$ has $5x=p+m\le3p$. We count prime factors of $n$, with multiplicity, that are not 1 modulo $m$.

| Offset $m$ | Scale $B$ | Seed size | Sufficient factor count |
|---:|---:|---:|---:|
| 29 | 6 | 4 | 11 |
| 59 | 12 | 6 | 24 |
| 179 | 36 | 9 | 81 |
| 389 | 78 | 8 | 187 |
| 419 | 84 | 12 | 198 |
| 509 | 102 | 8 | 247 |
| 1019 | 204 | 12 | 498 |
| 1259 | 252 | 18 | 612 |
| 10709 | 2142 | 24 | 5331 |
| 21419 | 4284 | 36 | 10674 |
| 39779 | 7956 | 36 | 19854 |

For every prime divisor $k\mid m-1$, the source gives two positive divisors $a,b\mid B$ and one residue $w$ satisfying $w^k=1$ and $aw+b=0$. A nonzero nonidentity residue $y$ generates a subgroup containing the full subgroup of order $k$ for some prime $k\mid\operatorname{ord}(y)$. Thus a power of $y$ equals $w$. Multiplying the divisor-residue set by $y$ must then increase its size as long as there are no two opposite represented divisors. Residue zero gives opposite divisors as soon as it is present. The original register admits either unweighted or weighted divisibility. Opposite divisors give its unweighted alternative with the literal $5x-p=m$.

The counting threshold is $\lfloor m/2\rfloor+1-\tau(B)$. Every divisor of $B$ is an initial distinct residue. An opposite-free set has at most $\lfloor m/2\rfloor$ elements. The standalone file `PrimeOrderOffsets.lean` supplies all eleven original bounded-witness conclusions. Each kernel certificate reduces to positive integer divisibility and at most three distinct prime-order roots per offset, even for the final modulus 39779. These thresholds use the generic growth bound. The exact finite-state analyses at 29 and 59 give the sharper thresholds 7 and 19, respectively, on their allowed residue rows. The remaining numbers with small factor counts continue to require a separate argument.
