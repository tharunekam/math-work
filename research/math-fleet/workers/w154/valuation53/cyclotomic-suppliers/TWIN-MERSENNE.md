# An uncharged part forces two Mersenne primes with twin exponents

Suppose 53 is the unique repeated odd prime of a unitary perfect integer. Write its binary valuation as $2m$ with $m$ odd. Let $q\ge 11$ be a prime, let $j\ge 2$ with $q^j\mid m$, and put $s=q^{j-1}$, $X=4^s$ and $u=2s+1$. Suppose the part for $q^j$ has zero 53-adic charge. Then the part contains four distinct primes
$$
r=2X-1,\qquad h=4X-3,\qquad t=8X-1,\qquad k=16X-3.
$$
Both $r=2^u-1$ and $t=2^{u+2}-1$ are terminals. Their respective ordinary suppliers are $h$ and $k$. In particular, $u$ and $u+2$ are twin primes. Moreover $q\equiv29\pmod{30}$ and $j$ is even.

The supplier partition and its cancellation identity come from the [cyclotomic supplier argument](CYCLOTOMIC-SUPPLIERS.md). The preceding [forced supplier pair](FORCED-SUPPLIER-PAIR.md) gives the least terminal $r$ and its selected parent $h$.

## Estimates for selected paths

Choose one ordinary child of each nonterminal. The selected edges partition the part into disjoint paths, one per terminal. If a selected parent $b$ supplies $a$, then $b+1=ca$ where $c$ is even and $c\equiv2\pmod3$. This uses the fact that all primes in this part equal 1 modulo 3. Thus $c=2$ or $c\ge8$, and $b-1\ge2(a-1)$. The sum of $1/(p+1)$ over a vertex $v$ and its predecessors on its path is strictly less than $2/(v-1)$.

Every terminal is a Mersenne prime with an odd prime exponent. If a collection of other terminals has exponents at least $u+2a$, their distinct exponents in increasing order are at least $u+2a,u+2a+2,\dots$. Their paths therefore contribute at most
$$
\frac{1}{X-1}\sum_{i=a}^{\infty}4^{-i}=\frac{4^{1-a}}{3(X-1)}.
$$
Indeed $2^{u+2i}-2\ge4^i(r-1)$ and $r-1=2(X-1)$. The product gap for the whole part satisfies
$$
\sum_p\frac1{p+1}\ \ge\ 1-\frac1{W}
=\frac{1-X^{1-q}}{X+1}>\frac{127}{128(X+1)}.
$$
The final inequality uses $X\ge4^{11}$ and $q\ge11$.

## Forcing the second terminal

The path ending at $r$ reaches $h$ by the preceding result. The multiplier 2 cannot immediately precede $h$ because $2h-1=8X-7$ is a multiple of 5 greater than 5. Here $s$ is odd and $X\equiv4\pmod5$. Any earlier segment either is empty or begins at a vertex at least $8h-1$. The entire path contributes at most
$$
\frac1{2X}+\frac1{4X-2}+\frac1{16X-13}.
$$
If there were no terminal of exponent $u+2$, the remaining terminals would start at $u+4$. Taking $a=2$ and replacing the three displayed denominators by $2(X-1)$, $4(X-1)$ and $16(X-1)$ bounds the whole sum by $43/[48(X-1)]$. This is less than $63/[64(X+1)]$ whenever $17X>361$. The product gap gives a contradiction. Thus $t=8X-1$ is a terminal and $u+2$ is prime.

## Forcing its supplier

Since $3\nmid s$ and $u=2s+1>3$ is prime, $s\equiv2\pmod3$ and $u\equiv2\pmod3$. Hence $u+4$ is divisible by 3 and cannot be a terminal exponent. After removing $r$ and $t$, all terminal exponents start at $u+6$. If $t$ has no selected parent of multiplier 2, its path contributes at most
$$
\frac1{8X}+\frac1{32X-5}.
$$
The second term bounds the segment starting at a possible predecessor at least $8t-1$. Add the bound for the path ending at $r$ and use $a=3$ for the remaining paths. The total is at most
$$
\frac{1}{X-1}\left(\frac12+\frac14+\frac1{16}+\frac18+\frac1{32}+\frac1{48}\right)
=\frac{95}{96(X-1)}<\frac{127}{128(X+1)}.
$$
The strict comparison is equivalent to $X>761$. Thus the selected parent of $t$ equals $k=16X-3$.

## Exponent restrictions

Primality of $2s+1$ excludes $s\equiv2\pmod5$. Primality of $2s+3$ excludes $s\equiv1\pmod5$. If $s\equiv3\pmod5$, then $11\mid 4X-3$ since $4$ has order 5 modulo 11 and $4^4\equiv3\pmod{11}$. Finally $5\nmid s$ since $q\ge11$. It follows that $s\equiv4\pmod5$.

The congruence $q^{j-1}=s\equiv2\pmod3$ forces $q\equiv2\pmod3$ and $j-1$ odd. An odd power can equal 4 modulo 5 only when the base is 4 modulo 5. Combining these congruences with the oddness of $q$ gives $q\equiv29\pmod{30}$ and even $j$.
