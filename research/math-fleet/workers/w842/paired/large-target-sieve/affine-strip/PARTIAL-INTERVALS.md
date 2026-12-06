# Equal-residue gap sieve for the 626-to-one strip

For every integer $11{,}999{,}743\le m\le56{,}063{,}258$ and every integer $m<c\le626m$, there is an exact $c$-coloring of the edges of the countably infinite complete graph in which every infinite induced complete subgraph avoids palette size $m$.

The preceding [full-residue intervals](LOCAL-INTERVALS.md) start at 56,063,259. The [uniform far-ratio theorem](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle/uniform-626.mjs) covers $c\ge626m$ for all $m\ge3$. Together these results give avoidance for **every $m\ge11{,}999{,}743$ and every $c>m$**. The new finite argument concerns gaps divisible by three. The [different-residue theorem](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/modulo-three/README.md) supplies all other gaps. That source credits Stacey and Weidl's congruence work, Ranđelović's cyclic-window construction and @ordinarybob's small homogeneous certificates. The preceding results are pinned at [ea01c7c8](https://github.com/tharunekam/math-work/tree/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired).

## From a residue witness to a coloring

Write $g=c-m=3h>0$. A certificate row lists three integers $e,q,z$. Its prime $q$ is the field order and its target interval is $z+2\le m\le e$. Set $u=e-q-2$. The program checks $709q<u$, $q^2\ge e$ and $u\le z\le e-2$. For each $g$ in this row's range it supplies an integer $2\le a\le709$ and at least one integer $L$ such that

$$
u\le L\le z,\qquad L\equiv -g\pmod a,\qquad g<(a-1)u,
$$

and no prime at most 709 divides $L$. The construction allows composite $a$. Set $b=(L+g)/a$ and $r=m-1-L$. Then $1\le r\le q+1$. From $aq\le709q<u\le L$ and $g<(a-1)L$ we obtain $q<b<L<e\le q^2$. The congruence gives integrality, and the absence of small prime factors gives $\gcd(L,a!)=1$.

Use $a$ anchors in one class and place $b$ distinct anchors in a second class in the affine plane of order $q$. Assign a different color to each of the $ab$ edges between classes. Map the $q+1$ directions onto $r$ fresh colors and give each second-class edge its direction's color. Give every remaining edge, including every edge involving the countably infinite tail, one fresh baseline color. Any set of more than $q$ points in the affine plane determines every direction, since the $q$ parallel lines in that direction partition the plane. In particular the full palette contains $1+ab+r=c$ colors.

With $x,y$ selected anchors in the respective classes, any infinite vertex subset has exactly $1+xy+d$ colors, where $0\le d\le r$. If this were $m$, then $xy=L+r-d\ge L>aq$, so $y>q$. All directions then occur and $d=r$, whence $xy=L$. Since $y\le b<L$, we have $2\le x\le a$. Such an $x$ has a prime factor at most $a$, contrary to the choice of $L$. This instantiates the [finite-field construction](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/large-target-sieve/field-directions.md) with residue certificates.

## Covering the positive gaps

The generator and verifier use the 198 integers $2\le a\le709$ relatively prime to 3 that are prime or at least 566. For each $a$, a mask records exactly those residues $h\bmod a$ for which some rough $L$ in $[u,z]$ satisfies $L\equiv-3h\bmod a$. Split $0<g\le625e$ into 25 intervals $(v,w]$ of width $25e$. A modulus is eligible for the entire interval if $(a-1)u>w$.

A prime modulus whose mask misses only 0 covers every $h$ not divisible by that prime. If the product of these distinct eligible primes exceeds $\lfloor w/3\rfloor$, this covers all positive $h$ in the interval. Otherwise choose three distinct eligible primes with the smallest unrepresented fractions. Any uncovered $h$ must have a missing residue for all three primes. Each such triple gives one residue class modulo their product. Enumerate the actual $h$ in that class between $\lfloor v/3\rfloor+1$ and $\lfloor w/3\rfloor$, inclusive, and require that another eligible modulus covers it. This also tests intervals containing several representatives of the same CRT class. Using $625e$ covers $625m$ simultaneously for every $m$ in the row.

## Reproducing the certificate

Run `node partial-intervals.mjs` beside [partial-intervals.csv](partial-intervals.csv). The 5,472 rows are consecutive in descending order. The first upper endpoint is 56,063,258 and the last inclusive lower endpoint is 11,999,743. The program checks the field bounds, residue masks and gap tests twice. Its first pass strikes successive multiples upwards, uses mixed-radix CRT and checks the represented integers in increasing order. Its second pass sieves odd integers downwards, forms CRT idempotents and checks those integers in decreasing order. The SHA-256 mask stream packs successive residues least-significant bit first in each byte and aligns each modulus at the next byte. Moduli appear in increasing order within each row. An independent discovery run tested 128,524,778 remaining positive multiples of three across all rows.

The [recorded results](verified-partial-intervals.json) give the CSV hash, residue-mask hash and verification counts. The exported `generatePartialEndpoints()` regenerates the CSV from the initial upper endpoint and a stopping threshold of 12,000,000. All 5,472 intervals used the first attempted length, four fifths of the field order. A native Lean proof of this extension remains open.
