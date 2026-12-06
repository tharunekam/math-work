# All total palettes for targets of at least six million

For every pair of integers $m\ge6{,}000{,}000$ and $c>m$, there is an exact $c$-edge-coloring of the countably infinite complete graph in which every infinite induced complete subgraph avoids palette size $m$.

The new interval is $6{,}000{,}000\le m\le7{,}998{,}338$. The [preceding all-total certificate](https://github.com/tharunekam/math-work/blob/4d1a1ee83c883c1b1cb744defd6b44e6fa4eb3b2/research/math-fleet/workers/w842/paired/large-target-sieve/affine-strip/ALL-TOTALS-512.md) starts at 7,998,339. On the new interval, the [ratio-400 theorem](RATIO-ENVELOPE.md) supplies $c\le400m$, the [ratio-512 theorem](https://github.com/tharunekam/math-work/blob/b53a3983bf8eca883b5639507a13f400762225f9/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle/balanced-slots-512.md) supplies $c\ge512m$, and the [different-residue theorem](https://github.com/tharunekam/math-work/blob/4d1a1ee83c883c1b1cb744defd6b44e6fa4eb3b2/research/math-fleet/workers/w842/paired/modulo-three/README.md) supplies $c\not\equiv m\pmod3$. We cover the remaining gaps by 520 finite intervals. The different-residue and far-ratio sources give their earlier combinatorial antecedents, including the congruence work of Stacey and Weidl and the constructions of Ranđelović.

## The divisor certificate

A CSV row gives the inclusive range $m_0\le m\le e$. Write $g=c-m=3h$. It suffices to cover $399m_0<g\le511e$ for this entire row. For each anchor size $400\le a\le1200$, let $q$ be the largest prime at most $(e-3)/(a+1)$. The verifier searches the integer interval

$$
e-q-2\le L\le m_0-2,\qquad L\equiv-g\pmod a.
$$

It checks $aq<e-q-2$. The greatest divisor $d$ of $L$ at most $a$ must be 1, 2 or 3 for the particular witness used. The row accepts a gap when

$$
g\le aq^2-L,\qquad d(L+g)<aL.
$$

Set $b=(L+g)/a$ and $r=m-1-L$. The inequalities give $q<b\le q^2$, $1\le r\le q+1$ and $d b<L$.

Take $a$ anchors in one class and $b$ points of the affine plane of order $q$ in another. Give each of the $ab$ interclass edges its own color. Partition the $q+1$ directions of the plane into $r$ nonempty groups, giving each second-class edge the color of its direction group. Color every remaining edge, including all edges meeting the countably infinite tail, with one fresh color. More than $q$ points determine every direction, by the pigeonhole principle applied to its $q$ parallel lines. The full graph therefore uses exactly $1+ab+r=c$ colors.

If an infinite subset with $x,y$ anchors of the two classes used $m$ colors, then $xy\ge L>aq$. Thus $y>q$ and its second-class palette contains all $r$ colors, forcing $xy=L$. Now $x$ divides $L$ and $x\le a$, so $x\le d$. Consequently $xy\le db<L$, a contradiction.

## Simultaneous coverage and independent replay

The original discovery sieve used factorizations $L=dR$ for $d\in\{1,2,3\}$, with every prime factor of $R$ greater than $a$. Every divisor of $L$ up to $a$ then divides $d$. The independent verifier enumerates *all* divisors from 4 through 1,200 in decreasing order to recover the smallest divisor at least 4 in each candidate. If this smallest divisor exceeds $a$, the greatest divisor at most $a$ is 3 when $3\mid L$, 2 when $2\mid L$, and 1 otherwise.

For each $a$ and residue of $h$, the program retains the largest certified gap. It divides $(399m_0,511e]$ into five consecutive bands. In each band it chooses three distinct prime anchor sizes and enumerates only triples of residues missing at the upper endpoint. For each resulting CRT class it tests every actual $h$ in the band against the available moduli. Product bounds can also discharge a band when enough distinct primes cover all their nonzero residues. The discovery used closed-form CRT idempotents and a descending traversal. The verifier reconstructs the classes by successive modular inverses and traverses the represented integers upwards. Both checked 129,712,478 individual candidates.

| Inclusive targets | Rows | CRT candidates |
| --- | ---: | ---: |
| 7,500,000–7,998,338 | 116 | 12,923,493 |
| 7,000,000–7,499,999 | 125 | 21,142,071 |
| 6,500,000–6,999,999 | 134 | 35,515,636 |
| 6,000,000–6,499,999 | 145 | 60,131,278 |

Run `node six-million.mjs` beside [six-million.csv](six-million.csv) and compare its output to [verified-six-million.json](verified-six-million.json). The CSV gives ordinary inclusive target endpoints, with no dependence on a randomized search. The exported `generateEndpoints()` reproduces them byte-for-byte. This bounded extension stops at six million. Native Lean certification of this construction remains open.
