# Uniform exclusion of pure 53-power halves

Let $k\ge0$, let $d$ be any positive divisor of 35, and let $q$ be an odd prime dividing $53^{2^k d}+1$. For every $1\le j\le9$ and $s\ge0$,

$$q\ne 2^j(53^s-1)+1.$$

Consequently, whenever the $j$-th half $h_j=1+(q-1)/2^j$ is integral, it cannot be a power of 53. This excludes pure powers at all dyadic levels, without assumptions on the primality of preceding halves or on unitary perfection.

## Reduction to fixed integers

Suppose the displayed equality holds. As $q>1$, $s\ge1$. Since $35/d$ is odd, $53^{35\cdot2^k}\equiv-1\pmod q$. The order of $53^{35}$ modulo $q$ is exactly $2^{k+1}$. If $t$ is the order of 53, the order formula for powers now shows that the odd part of $t$ divides 35 and $v_2(t)=k+1$.

Set $A=2^j$, $B=A-1$, $E=35\cdot2^{j+2}$, and $D=A^E-B^E$. Since $53\equiv1\pmod4$ and $v_2(53-1)=2$, factoring $53^s-1$ gives $v_2(53^s-1)=2+v_2(s)$. Hence $v_2(q-1)=j+2+v_2(s)$. Since $t\mid q-1$, the order $t/\gcd(t,s)$ of $53^s$ has 2-adic valuation at most $j+2$. Its odd part divides 35. Thus $(53^s)^E\equiv1\pmod q$. From $A53^s\equiv B\pmod q$ we obtain $q\mid D$.

The size bound is
$$2^{5s}<53^s<q\le D<2^{jE}.$$
It gives $5s<jE$. The valuation bound gives $2^{k-j-1}\mid s$ whenever $k\ge j+1$. Thus a level $k\ge j+1$ with $5\cdot2^{k-j-1}\ge jE$ is impossible. This accounts for all sufficiently high levels without computation of any gcd.

The cutoff also extends to arbitrary positive odd $d$. Replace 35 by $d$ in the order argument, set $u=d2^{j+1}$, and factor the difference as $(A^u-B^u)(A^u+B^u)$. The prime $q$ divides one of the two factors, both smaller than $2^{1+ju}$. Therefore, for $k\ge j+1$, a pure power at depth $j$ requires
$$5\cdot2^{k-j-1}<1+jd2^{j+1}.$$
For $d\mid35$, $k\ge24$ and $1\le j\le8$, this inequality fails already at the weakest endpoint $k=24$, $j=8$, $d=35$, where $163840>143361$. In particular the prime halves through the depth-eight compositeness bound at level 24 exclude pure powers by size alone.

## Finite calculation

For each remaining pair $(j,k)$, compute $G_{j,k}=\gcd(D,53^{35\cdot2^k}+1)$ by successive modular squaring, starting at $53^{35}\bmod D$. Since $q$ must divide $G_{j,k}$, it suffices to check every positive $s$ for which $2^j(53^s-1)+1\le G_{j,k}$. The expression is strictly increasing in $s$. None divides its corresponding gcd.

| Depth $j$ | Levels checked, starting at 0, through | Nonunit gcds | Largest gcd | Divisibility tests for $s$ |
|---:|---:|---:|---:|---:|
| 1 | 7 | 3 | 793825 | 5 |
| 2 | 10 | 3 | 793825 | 4 |
| 3 | 13 | 5 | 793825 | 7 |
| 4 | 15 | 6 | 1936933 | 3 |
| 5 | 18 | 7 | 48423325 | 8 |
| 6 | 20 | 8 | 4605697 | 6 |
| 7 | 22 | 8 | 48423325 | 6 |
| 8 | 24 | 8 | 4605697 | 4 |
| 9 | 26 | 10 | 48423325 | 7 |

There are 164 cells, 58 nonunit gcds, and 50 tests of candidate divisors with $1\le s\le3$. The only nonunit gcd at levels $k\ge13$ is $G_{8,14}=65537$. Its half at depth 8 is $257$, which is also inconsistent with the proposed form.

The nine TSV receipts record every exact gcd. From this directory, run

~~~sh
python -I replay.py
~~~

The Python replay checks every row independently of the GMP executable. It factors $D$ as $(A^{35}-B^{35})\prod_{i=0}^{j+1}(A^{35\cdot2^i}+B^{35\cdot2^i})$, verifies these factors are pairwise coprime, and calculates the gcds by repeated squaring on each smaller factor. It also repeats the size cutoffs and the complete enumeration in $s$. To regenerate any individual table directly, for example at depth 8, run

~~~sh
g++ -std=c++17 -O2 -Wall -Wextra -Werror verify.cpp -lgmpxx -lgmp -o verify
./verify 8
~~~
