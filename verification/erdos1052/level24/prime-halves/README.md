# Short prime-halving paths in the repeated-53 case

Let $n$ be unitary perfect, with 53 its unique repeated odd prime, $a=v_2(n)\equiv2\pmod4$, and $v_{53}(n)=2^kt$ with $t$ odd and $k\ge13$. Put $X=53^{2^k}$, $R=(X^t+1)/2$, $C_1=(X+1)/2$, and $C_d=\Phi_{2d}(X)$ for $1<d\mid t$. A prime half means that $(p+1)/2$ itself is prime. Starting at $p$, consecutive prime halves have values $h_j(p)=1+(p-1)/2^j$.

Whenever $C_d\not\equiv1\pmod{11}$, some prime $p\mid C_d$ has a **composite half at depth at most eight**. All prior terms are distinct primes in $n$, and the first composite term still divides $n$. Witnesses chosen in different sectors have disjoint prime prefixes.

At $k=24$, if $35\mid t$, there are four separate witnesses. If every prime in these four sectors has seven consecutive prime halves, the sectors and their first seven generations contain **at least 160 distinct primes larger than 53**, and $a\ge166$.

## The factors and the forbidden divisor

The unitary divisor identity is $\prod_{\ell\mid n,\ \ell\ \mathrm{prime}}(1+\ell^{v_\ell(n)})=2n$. Its 53-component gives $R\mid n$. The odd integer $R$ is coprime to 53 and therefore squarefree. The cyclotomic factorization $R=\prod_{d\mid t}C_d$ has positive, pairwise coprime factors greater than one. The binary component $2^a+1$ supplies 5 and the component $5+1$ supplies 3. Both are simple primes of $n$. If 11 divided $n$, then $11+1$ and $5+1$ would supply two copies of 3. Thus $11\nmid n$. [Cyclotomic supplier argument](../fermat-indices/cyclotomic.md)

Let $p$ be a prime divisor of $R$. The order of $53^t\bmod p$ is exactly $2^{k+1}$ because its $2^k$-th power is $-1$. Hence $p\equiv1\bmod 2^{k+1}$. The terms $h_0,\ldots,h_9$ are integers greater than 11, and $h_0,\ldots,h_8>53$. Whenever $h_j$ is a prime divisor of $n$, its exponent is one, so $h_{j+1}\mid n$.

## The bound and the counting alternative

If $C_d\not\equiv1\bmod11$, some prime $p\mid C_d$ differs from 1 modulo 11. The powers $2^j$ for $0\le j\le9$ enumerate every nonzero residue. Exactly one such $j$ has $p\equiv1-2^j\bmod11$, equivalent to $11\mid h_j(p)$. A chain prime through $h_{j-1}$ would give $h_j\mid n$. Indices 0 and 1 are impossible because $p$ and $(p+1)/2$ already divide $n$. Hence a composite occurs by depth $j-1\le8$. The ten-cycle calculation also appears for a growing chain in the earlier prime-path classification. The selection of a prime in each cyclotomic factor uses the unitary hypotheses. [Previous classification](../../prime-path-classification.md)

Suppose every prime $p\mid C_d$ has $h_1,\ldots,h_7$ prime. Then $11\nmid h_i$ for $0\le i\le8$. The seed $p$ is 1 or 6 modulo 11. These are the only exceptions to $1-2^j$ for $0\le j\le8$, since $1-2^9\equiv6$. Write $b_d\in\{0,\ldots,9\}$ for the discrete logarithm of $C_d$ to base 6 modulo 11. The number of seeds congruent to 6 is $b_d$ modulo 10 and at least $b_d$. Squarefreeness makes these distinct primes.

Prime prefixes from different seeds are disjoint even at different depths. If equal vertices occur at the same positive depth, applying $x\mapsto2x-1$ repeatedly identifies their seeds. If they occur at unequal depths, applying that inverse the smaller number of times makes one seed a positive-depth vertex of the other path. That seed would be supplied both by the 53-component and by the preceding ordinary prime. Its square would divide $2n$. Each individual path decreases strictly.

At $k=24$, $X\equiv9\bmod11$, which has order five. The table counts all large primes in each sector and its first seven generations when every seed in the sector has seven prime halves.

| $d$ | $C_d\bmod11$ | $b_d$ | Minimum number of distinct large primes |
|---:|---:|---:|---:|
| 1 | 5 | 6 | 48 |
| 5 | 9 | 4 | 32 |
| 7 | 6 | 1 | 8 |
| 35 | 2 | 9 | 72 |

For $d=35$ the residue is $(1+X^{35})(1+X)/((1+X^5)(1+X^7))\bmod11$. Each large prime contributes at least one to $v_2(2n)$. The separate components for 3, 5, and 53 contribute at least $2+1+1$. Thus 160 large primes force $a\ge163$. Since $a\equiv2\bmod4$, this gives $a\ge166$.

## Arbitrarily many pairs of factors

Let $r\ne5$ be an odd prime with $r\not\equiv1\bmod5$, and suppose $5r^s\mid t$. The residue $X\bmod11$ has order five. For $j\ge1$, the quotient $(1+X^{r^j})/(1+X^{r^{j-1}})$ is $C_{r^j}$ and differs from 1 modulo 11. The two exponents differ modulo five, and the denominator is a unit. Inserting a factor of 5 gives
$$
 C_{5r^j}=\frac{C_{r^j}(X^5)}{C_{r^j}(X)}\equiv C_{r^j}^{-1}\pmod{11},
$$
where $C_{r^j}(Z)=(1+Z^{r^j})/(1+Z^{r^{j-1}})$ and $C_{r^j}(1)=1$. For $j=0$, $C_1C_5=(1+X^5)/2\equiv1$ and $C_1\ne1\bmod11$. Thus **all $2(s+1)$ factors** have separate short-compositeness witnesses. The nonzero discrete logarithms in each pair add to ten as ordinary integers.

Let $P=s+1$ and let $G$ count the pairs in which every seed has seven prime halves. Each such pair contributes at least 80 distinct large primes. Each other pair contributes at least its two distinct seeds and exhibits a composite by depth seven. It follows that $a\ge3+2P+78G$. In particular, when $G=P$, $a\ge80(s+1)+6$. These estimates leave the uniform upper bound on the binary valuation open.

[Finite residue and factor checks](verify_prime_halves.py)

## Extensions and verification

- [Component residues for every odd index](ComponentSpectrum.md) and [the direct residue check](verify_component_spectrum.py).
- [Exact count of active components at fixed odd multiplier](DivisorCounts.md) and [its independent check](verify_divisor_counts.py).
- [Uniform exclusion of pure 53-power halves at depths one through nine](alllevels/README.md), with complete finite receipts for every remaining level.
- [Level-24 restrictions on the possible mixed cofactor](powers.md) and [primality certificates for the local examples](verify_powers.py).
- [Lean source for the finite modulo 11 and conditional prime-prefix arguments](../../../../lemmas/Level24PrimeHalves.lean). The separate kernel job targets the ten named declarations in this module. The broader unitary-perfect and cyclotomic deductions above are mathematical arguments.
