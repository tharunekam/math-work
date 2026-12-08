# All maximizing Jacobsthal supports through rank 43

Combining these 28 newly enumerated ranks, the fourteen [nonprimorial ranks](../rank-maximizer-census/README.md), and the elementary case $k=1$ gives a complete unrestricted classification at **all 43 ranks** for which Ziller established $H(k)$. At ranks 2 through 43 there are **292,744 normalized maximum-gap phases**, **6,386 distinct support patterns**, and **296 irredundant physical-start systems**. Rank 1 adds one unrestricted support pattern, one normalized phase and one physical system. The counts classify arbitrarily large prime factors.

Rank 29 has 244,772 normalized phases and 4,120 support patterns, including seven small prime supports to which *any four distinct* primes at least 155 can be added. The earliest physical maximum-gap start is $2513432585280874881594603987999451$ at both ranks 28 and 29. Their respective gaps have widths 300 and 312. At ranks 2, 3 and 4 the first physical start is 1.

## Source completeness and normalization

Ziller proved that all balanced covers at ranks $2\le k\le19$ use primes through $p_k$. His 2019 numerical file enumerates the remaining balanced covers at ranks 20 through 43 which use at least one prime larger than $p_k$. When the primorial itself attains the maximum, all maximizing primorial phases also have to be included. Ziller and Morack's 2016 numerical file gives exactly those primorial phases. This contribution combines the two sources at every previously omitted rank with equality of the primorial and unrestricted maxima. At ranks 21, 22, 26, 29 the respective counts of additional nonprimorial balanced phases are 48, 180, 320, 2074. [Ziller 2019, Proposition 2.8, Tables 1–2 and §3.2](https://arxiv.org/pdf/1903.11973) · [2019 balanced data](https://arxiv.org/src/1903.11973v2/anc/remainders_c.txt) · [Ziller–Morack 2016, primary data](https://arxiv.org/src/1611.03310v2/anc/remainders.txt)

For $2\le k\le42$, $H(k)>H(k+1)/2\ge\Omega(k+1)+1$, so every maximizing modulus is even, by Ziller's parity formula. At $k=43$ his separate bound $\Omega(44)<320$ gives the same conclusion. Put $m=(H(k)-2)/2$ and $B=\max(3,m)$. A phase has $k-1$ odd rows covering half-indices $1,\ldots,m$. Every prime $p\ge B$ hits at most one half-index. These rows are anonymized immediately, even when a seed from the primorial includes such a prime. Each normalized row is represented by that one half-index. This preliminary step reduces 4,157 published seed rows to 4,142 distinct normalized roots across ranks 2 through 43.

The same reverse substitution as in the [fourteen-rank proof](../rank-maximizer-census/README.md) now uses each selected $p\le p_k$ below $B$ having just one private half-index. Replace it by any unused prime $p_k<q<B$ at that position, or by an anonymous singleton. Reverse steps that replace one anonymous row by another leave the normalized state unchanged. Thus the normalization commutes with reversal, including when $B\le p_k$. Conversely any normalized state expands to actual maximizing moduli using any distinct primes at least $B$ for its free positions. The threshold $B\ge3$ ensures that 2 always remains the parity prime. For one support pattern with $d$ free positions and $u$ oriented normalized phases, every choice of its $d$ large primes gives exactly $u d!$ maximum gaps per squarefree radical period.

At rank 1, every prime power $p^e$ has maximum spacing 2. A positive start $a$ realizes that value for exactly $\omega(a+1)$ distinct prime radicals, and every positive start occurs. This rank has physical period one.

## The additional 28 finite classifications

The support column counts possible small-prime sets, including 2. For each set its size determines the number of free primes. The location column counts irredundant systems of congruences on the actual positive left endpoint.

| Rank | Gap | Balanced input rows | Normalized phases | Supports | Location systems | First positive start |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 1 | 1 | 1 | 1 | 1 |
| 3 | 6 | 2 | 1 | 1 | 1 | 1 |
| 4 | 10 | 2 | 1 | 1 | 1 | 1 |
| 5 | 14 | 2 | 1 | 1 | 1 | 23 |
| 6 | 22 | 2 | 1 | 1 | 1 | 199 |
| 7 | 26 | 2 | 1 | 1 | 1 | 2297 |
| 8 | 34 | 2 | 1 | 1 | 1 | 30013 |
| 9 | 40 | 12 | 8 | 2 | 2 | 2161 |
| 10 | 46 | 2 | 1 | 1 | 1 | 9699667 |
| 11 | 58 | 2 | 1 | 1 | 1 | 223092841 |
| 12 | 66 | 24 | 52 | 4 | 4 | 8903033 |
| 13 | 74 | 2 | 1 | 1 | 1 | 200560490093 |
| 14 | 90 | 48 | 418 | 16 | 2 | 3357759373 |
| 15 | 100 | 24 | 136 | 8 | 4 | 1268294332273 |
| 16 | 106 | 240 | 730 | 16 | 10 | 74651409073 |
| 17 | 118 | 60 | 130 | 4 | 10 | 1665649181661349 |
| 18 | 132 | 12 | 68 | 8 | 2 | 39456383054849029 |
| 19 | 152 | 144 | 6270 | 119 | 6 | 11102324540952551 |
| 20 | 174 | 52 | 3984 | 99 | 4 | 12863456164715341127 |
| 21 | 190 | 72 | 1374 | 68 | 6 | 26305728174307483316299 |
| 22 | 200 | 324 | 11446 | 197 | 20 | 1118924990623530345137 |
| 23 | 216 | 16 | 802 | 64 | 4 | 184972071897021174366145403 |
| 25 | 258 | 4 | 146 | 37 | 2 | 81200661079984085669975099108821 |
| 26 | 264 | 360 | 7174 | 366 | 30 | 65763559564467868690301402612807 |
| 28 | 300 | 24 | 2992 | 252 | 4 | 2513432585280874881594603987999451 |
| 29 | 312 | 2278 | 244772 | 4120 | 70 | 2513432585280874881594603987999451 |
| 31 | 354 | 2 | 22 | 11 | 2 | 12330182926342827161895661360365090238883360567 |
| 32 | 378 | 2 | 24 | 12 | 2 | 308259580380061819852919687518390515796895630509 |

The data include each fixed small-prime support, its number of oriented phases, exact support counts by the number of free rows, each retained physical congruence system, the least physical period with CRT witnesses for its prime factors, the exact start density, and the multiplicity distribution by periodic component. A support is encoded by a hexadecimal bitmask in the accompanying ordered prime basis. Bit zero is 2. [Full census and physical systems](complete-census.json) · [All small-prime support multiplicities](support-counts.json) · [Numerical input rows](balanced-input.json)

The physical-start interpretation and the arithmetic formula for the number of radicals per start follow the [physical-location theorem and its multiplicity proof](https://github.com/tharunekam/math-work/pull/536). In particular the table records the least positive integer at which some rank-$k$ maximizer attains its full gap, without restricting prime sizes.

## Independent replay

Two separate programs enumerated every state and every transition. The first used prefix and suffix unions of bitmasks; the second accumulated site-by-site coverage counts. They agreed on every small-prime support multiplicity and all 2,251,216 reverse transitions at ranks 2 through 43. At rank 29 alone they both counted 2,015,208 transitions. The attached Python replayer reconstructs the 28 additional ranks and verifies all conditional density masses and period witnesses. Run `python3 verify.py`; to compare the full set of seed rows to both original files, run `python3 verify.py remainders.txt remainders_c.txt`.
