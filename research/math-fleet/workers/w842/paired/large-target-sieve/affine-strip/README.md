# An affine-plane construction for the full strip through ten times the target

For every integer $m\ge1501$ and every $m<c\le10m$, there is an exact $c$-coloring of the edges of the countably infinite complete graph with no infinite induced clique using exactly $m$ colors. The same construction works for $m\ge1251$ when $c\le2m$. Both statements hold without an upper bound on $m$. Combining the first result with the separately verified all-$c$ family through $m=1564$ covers the full strip $3\le m<c\le10m$. [Companion small-target results](../../affine-grid/direction-cycle/balanced-range-1564.md)

## The coloring

Set $g=c-m$. Fix positive integers $a,b$ with $a\ge2$, put $r=c-1-ab$ and $L=ab-g=m-1-r$, and choose a prime $q$. The sufficient conditions are
$$
 1\le r\le q+1,\quad b\le q^2,\quad b<L,\quad aq<L,\quad \gcd(L,a!)=1.
$$
Take anchor classes $A,B$ of sizes $a,b$ and an infinite tail. Color each edge between the two anchor classes privately. Use one baseline color within $A$ and for every edge meeting the tail. Label $B$ by distinct points of the affine plane $\mathbb F_q^2$. Map its $q+1$ directions surjectively onto $r$ fresh colors and give each edge in $B$ the color of its direction. More than $q$ points determine every direction, since each direction partitions the plane into $q$ parallel lines. Also $L=ab-g<ab$ and $aq<L$, so $b>q$. The full coloring consequently uses exactly $1+ab+r=c$ colors.

Every infinite clique contains a tail vertex. If it selects $x$ vertices of $A$ and $y$ of $B$ and sees $z$ internal $B$ colors, its palette size is $1+xy+z$. If this equals $m$, then $xy=L+r-z\ge L$. Since $x\le a$ and $aq<L$, this gives $y>q$, whence $z=r$ and $xy=L$. The choice $x=1$ would require $y=L>b$. Each $2\le x\le a$ has a prime factor dividing $a!$, also impossible. The proof uses primality of $q$. Composite values of the anchor size $a$ are permitted in the finite witnesses.

The rainbow bipartition follows the approach in Ranđelović’s work on Erickson’s problem. The finite affine-plane direction argument supplies a deterministic way of forcing every large $B$ subset to see the whole internal palette. Separate work uses the same direction principle for a large-target bound without a restriction to this strip. [Ranđelović, *Exactly Colored Complete Subgraphs of Infinite Graphs*](https://arxiv.org/abs/2512.04233) · [Companion bound for large targets](../field-directions.md)

## Finding the anchor classes

Let $K\in\{2,10\}$ with $c\le Km$. In the general construction choose the first prime $a>K$ that does not divide $g$. Write $D$ for the product of all primes strictly between $K$ and $a$. Then $D\mid g$, $a\nmid g$, and $g\le(K-1)m$.

Suppose that every interval of $W$ consecutive integers $b$ contains one with $\gcd(ab-g,a!)=1$. Search the last $W$ integers at or below $\lfloor(c-2)/a\rfloor$. For any resulting $b$, the residual count satisfies $1\le r\le aW$. Write $u=aW$. In the parameter ranges used below $c\ge u+a+2$, so the whole search interval is positive. We have $b\le(c-2)/a<Km/a<m$, and $L\ge m-u-1$.

For $K=10$ let $q_0$ be the least prime at least $u$. It suffices that
$$
m\ge\max\!\left(aq_0+u+2,\ \left\lceil\frac{a(u+1)}{a-K}\right\rceil,\ 3(u+1),\ u+a+2\right).
$$
The second inequality gives $b<L$. When $b\le q_0^2$ take $q=q_0$. Otherwise Bertrand’s postulate gives a prime $q$ between $\lceil\sqrt b\rceil$ and $2\lceil\sqrt b\rceil$. Here $q>q_0\ge r$ and $m>b>q_0^2\ge16a^2$, the last condition verified for every explicit stratum. Consequently $aq<2a\sqrt m+2a<2m/3\le L$. This establishes all the graph conditions.

For the separate $K=2$ check it suffices that $m\ge\max(3(u+1)+1,(2a+1)u+2,32a)$. Then $b<2m/3<L$. Take the least prime at least $\max(2,r-1,\lceil\sqrt b\rceil)$. If the first two terms control this maximum, Bertrand gives $aq\le2au<L$. If the square root controls it, $aq<2\sqrt{2am}+2a\le m/2+m/16< L$. These cutoffs are sufficient conditions; the finite calculation directly tests tuples below them.

### Certified interval widths for primes up to 41

For every $p<a$, the condition $p\nmid ab-g$ deletes one residue class of $b$ modulo $p$. For $p=a$ the condition holds automatically. Let $Q$ be the product of the primes $p<a$ up to 11. By the Chinese remainder theorem, the allowed $b$ for these primes form one translate of the integers coprime to $Q$. In any interval of length $W$, count their minimum over all $Q$ cyclic starts. For each remaining prime $11<p<a$, its forbidden integers form a progression $b=b_0+pj$ of length at most $\lceil W/p\rceil$. Because $ap$ is a unit modulo $Q$, allowed indices $j$ in this progression again form a translate of the reduced residues. Subtract their largest possible number in an interval of that length for each prime. The verifier enumerates every cyclic start. The successive widths for $a=3,5,7,11,13,17,19,23,29,31,37,41$ are $2,4,6,10,14,22,26,44,54,58,72,90$, with a strictly positive remainder in every row.

For $K=10$ the four nonempty finite strata and their checks are as follows. Each direct search uses the prescribed prime $a$ and its interval. If necessary the verifier also tries anchor sizes $2$ through $47$. Every accepted tuple is then checked against the graph conditions by fresh arithmetic.

| First prime | Direct tuples | Alternate tuples | Remaining |
|---:|---:|---:|---:|
| 13 | 1,822,366 | 12,446 | 0 |
| 17 | 1,286,490 | 23,823 | 0 |
| 19 | 167,752 | 3,216 | 0 |
| 23 | 45,714 | 214 | 0 |

For each tested $m$ below its stratum cutoff, there are exactly $\lfloor (K-1)m/D\rfloor-\lfloor (K-1)m/(aD)\rfloor$ admissible positive gaps. The verifier counts the actual cases against this identity. All 3,362,021 pairs in the ratio-ten finite calculation have witnesses. For $K=2$ it also runs the direct-prime construction all the way down to $m=3$. This gives 54,534 witnesses. All 2,300 exceptions to that particular search have $m\le1250$.

### Arbitrarily large first primes

For $a\ge43$ let $k$ be the number of primes less than $a$. In a length-$W$ interval inclusion–exclusion and the Chinese remainder theorem give at least $W\prod_{p<a}(1-1/p)-2^k$ integers avoiding all forbidden classes. Each congruence count differs from its expected interval length divided by the modulus by less than one. The $i$-th prime is at least $i+1$, so the product is at least $1/(k+1)$. Consequently $W=(k+1)2^k+1$ suffices.

For $K=10$, $a=43$ has $k=13$, $W=114689$ and $D=1{,}448{,}810{,}778{,}701>9\cdot8a^2W=15{,}268{,}317{,}192$. On passing to the next prime $a'<2a$, the new width is at most $3W$. The threshold $9\cdot8a^2W$ therefore grows by a factor less than 12, whereas $D$ grows by $a\ge43$. This proves $m\ge g/9\ge D/9>8a^2W$ for all such $a$. For $K=2$, its preceding product contains the product for $K=10$, and $g\le m$ gives the same inequality.

In either case $L\ge m-aW-1>3m/4$ and $b<10m/a<L$. If $b\le(aW)^2$, choose a prime at least $aW$ and less than $2aW$, so $aq<2a^2W<m/4$. Otherwise choose a prime at least $\lceil\sqrt b\rceil$ and less than $2\lceil\sqrt b\rceil$. Then $q\ge r$, $b\le q^2$, and $aq<2a\sqrt m+2a<3m/4$, since $m>16a^2$. Thus all the requirements hold for arbitrarily large $m$.

## Reproduction

Run `node near-strip.mjs` and compare the emitted JSON with [verified.json](./verified.json). The program checks every finite witness independently of the search predicates, all cyclic extrema, the count of admissible gaps, and the base of the large-prime induction. It records deterministic FNV-1a checksums of the witnesses in enumeration order. This packet contains a mathematical proof and an exact finite verifier. It does not contain a Lean formalization of the new strip theorem.
