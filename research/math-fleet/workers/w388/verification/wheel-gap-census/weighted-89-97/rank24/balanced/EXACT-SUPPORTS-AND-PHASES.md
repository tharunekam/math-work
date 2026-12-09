# Every rank-24 maximizing modulus and every maximum gap

Let $j(n)$ be the largest spacing between consecutive units modulo $n$. Let
$$
R=2\cdot3\cdot5\cdots61\cdot73\cdot79\cdot89\cdot101
 =6080178434649003314926397111010,
$$
where the initial product contains all primes through 61. For every $n$ with exactly 24 distinct prime factors,
$$
 j(n)=236\quad\Longleftrightarrow\quad \operatorname{rad}(n)=R p q
$$
for distinct primes $p,q$ outside $R$. Each such $n$ has exactly $4n/\operatorname{rad}(n)$ gaps of size 236 in its cyclic unit sequence, counted by their left endpoints modulo $n$.

## Arithmetic inputs and the historical table

Hajdu and Saradha established the global upper bound $H(24)=236$, the primorial value $h(24)=234$, and the forward divisibility assertion that every maximizing modulus contains the 21 primes
$$
 S=\{p\le61:p\text{ prime}\}\cup\{73,89,101\}.
$$
Our finite enumeration uses these three assertions. Table 1 in the authors' publicly accessible manuscript also states that every prime outside $S$ can be omitted from some maximizing modulus. At rank 24 the latter assertion excludes 79 from the mandatory set. The exact enumeration here gives 79 as a mandatory additional prime. We verified the manuscript text at the University of Debrecen and the copy posted by an author. We have not compared a separate AMS typeset copy. [Hajdu and Saradha, Theorems 1.2 and 1.3 and Table 1](https://math.unideb.hu/sites/default/files/inline-files/jacobsrevsaradha.pdf)

Ziller proved a balancing lemma in Proposition 2.7, tabulated twelve balanced rank-24 covers, and published all their residues. Our independent enumeration reconstructs every residue in all twelve rows. The normalized coverage and reverse replacement argument below gives the full unrestricted classification and multiplicities. [Ziller, *New computational results on a conjecture of Jacobsthal*, Proposition 2.7 and Table 2](https://arxiv.org/abs/1903.11973) · [Published residue arrays, rank 24](https://arxiv.org/src/1903.11973v2/anc/remainders_c.txt)

## Parity and oriented gap starts

A maximizing modulus contains 2. A left endpoint $a$ of a gap of size 236 must be odd. The row modulo 2 covers the offsets $1,3,\ldots,235$ from $a$; every even offset $2i$ with $1\le i\le117$ must be covered by an odd prime. For an odd prime $l$ the associated half-index residue is $r_l=-a/2\bmod l$. Conversely, one assignment of these residues covering $[1,117]$ gives one oriented left endpoint modulo the radical, by CRT with $a\equiv1\bmod2$. Since no gap exceeds 236, both $a$ and $a+236$ are units. This gives a bijection: a residue vector describes the entire CRT phase, not only a representative point among several starts. In a period of length $n$ each start occurs $n/\operatorname{rad}(n)$ times.

Every row has a private site, meaning a site it alone covers. If an odd row has no private site, move its class to 118. This still covers $1,\ldots,117$ and now covers 118 as well, giving a strictly longer physical interval after restoring the parity row. This contradicts the 236 upper bound.

## Exact balanced enumeration

Call a half-cover balanced if every prime above the 24th prime, 89, has at least two private sites. Every such prime is at most 116 and its two private sites are precisely $r,r+l$, where $1\le r\le117-l$. Start with the 20 mandatory odd primes in $S$. The three additional primes of a balanced cover belong to
$$
\{67,71,79,83,97,103,107,109,113\}.
$$
This gives 84 supports. For each, select the two private sites for each prime above 89, require all these positions distinct, and forbid all other rows from those positions. Then branch on the classes of 3, 5 and 7.

At each remaining search node retain the uncovered sites and the unassigned rows. A candidate class meeting at least two of the sites is tried as an individual branch. All singleton classes of the chosen row form the remaining branch, keeping precisely those original allowed classes. A class meeting zero sites cannot obtain a private site. A row currently having only singleton choices can be deferred because later deletions of sites cannot create a multiple hit. If the number of sites exceeds the number of rows, the excess must be paid by multiple hits. A row hitting at most $m$ sites pays at most $m-1$ of this excess. Summing those capacities gives a safe rejection bound, independent of the heuristic for choosing the next row. If the numbers are equal, private sites force a bijection between the remaining rows and sites, and each chosen class must meet the residual set in just its assigned site. Enumerating these finite matchings recovers all completions. Fewer sites than rows contradicts the need for one private site per remaining row.

The run visited 135,596 pairwise-disjoint assignments of the primes above 89 and 26,754 choices of the three smallest residues, then 801,386 search nodes. Six terminal matching tests produced twelve complete profiles. Their canonical sorted residue vectors agree entry for entry with Ziller's twelve. A separate relaxed search covering the 56 supports without 79 permits each deferred row to cover any single uncovered site and still finds no feasible completion. That run visited 389,000 nodes from 17,478 small-prime roots.

## The two fixed residue patterns

One orientation of the fixed odd rows has the following half-index residues. The other is its reflection $r_l\mapsto118-r_l\bmod l$.

| Prime | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 47 | 53 | 59 | 61 | 73 | 79 | 89 | 101 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Residue | 2 | 4 | 3 | 4 | 7 | 8 | 2 | 13 | 3 | 26 | 30 | 22 | 12 | 6 | 43 | 16 | 51 | 18 | 27 | 28 | 1 |
| Private sites after repair | 18 | 12 | 9 | 6 | 6 | 4 | 4 | 4 | 2 | 2 | 2 | 2 | 2 | 2 | 2 | 2 | 2 | 2 | 2 | 2 | 2 |

Only 58 and 60 remain uncovered. Every prime outside $R$ is at least 67. Its class through 58 or 60 contains exactly that site in $[1,117]$. Thus any two distinct outside primes work as the two repairs in either order. The twelve balanced profiles are the two orientations times the six ordered choices of distinct repair primes from $\{67,71,83\}$.

## Why this accounts for unbalanced assignments

In any unbalanced maximizer choose a prime above 89 with one private site. An odd prime at most 89 is missing, since there are 23 available odd primes through 89 and 23 rows altogether. Use that missing prime at the private site, leaving every other row unchanged. The number of selected primes above 89 decreases by one. Repetition terminates at a balanced cover.

In each replacement the new small row has exactly the one old private site as its own private site. Every other site had an unchanged covering row. In the reverse direction one can consequently remove only a row with exactly one private site. Start in either of the two fixed patterns with its repairs. All 21 fixed odd rows have at least two private sites; only the two repairs have one. A reverse replacement must hit exactly its predecessor's private site, which is 58 or 60. Its new prime exceeds 89 and therefore covers just that one site. The fixed rows and both repair locations persist through every reverse step. This proves necessity. The direct construction already proved sufficiency.

The two assignments of repair rows differ at each of the two primes because 58 and 60 are incongruent there. The two reflected orientations differ in the permanent row modulo 29. This gives four distinct starts per radical period.

## Reproduction

Run `node enumerate-balanced.mjs` to regenerate the 84-case JSON. Its final assertion compares every reconstructed prime and residue of all twelve balanced solutions with the two tabulated templates. Run `python3 exclude-without-79.py` to check the independent relaxed exclusion on all 56 prime triples without 79. The file `balanced-census.json` contains the complete per-case outcomes. No heuristic or floating-point decision can change the result: a floating-point score orders the branches; every rejection uses exact integer site counts.
