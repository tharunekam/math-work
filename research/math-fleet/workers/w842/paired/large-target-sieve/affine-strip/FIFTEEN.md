# Extending the exact-color strip from ten to fifteen

For all integers $3\le m<c\le15m$, an exact $c$-coloring of the countably infinite complete graph can avoid every infinite $m$-colored clique. The original [strip through $10m$](./README.md) already handles $c\le10m$. Here we check $10m<c\le15m$ for $m\ge1565$. The all-$c$ results through $m=1564$ supply the lower range. [Small-target source](../../affine-grid/direction-cycle/balanced-range-1564.md)

## A sharper product obstruction

Keep the two finite anchor classes of sizes $a,b$, their private cross edges, and the baseline color of the original construction. Set $r=c-1-ab$ and $L=m-1-r$. As in Ranđelović’s bipartite argument, it suffices to exclude the actual products $xy=L$ with $1\le x\le a$ and $1\le y\le b$. Test the integers $x$ from $\lceil L/b\rceil$ to $a$ for divisibility into $L$. This can succeed even when $L$ has a small prime factor. [Ranđelović, *Exactly Colored Complete Subgraphs of Infinite Graphs*, §2](https://arxiv.org/html/2512.04233v1)

If $r>1$, choose a prime $q$ with $r\le q+1$, $b\le q^2$ and $aq<L$ and use the finite affine plane. If the palette of an infinite clique were $m$, its selected classes would satisfy $xy\ge L$. Then $y>q$, so every one of the $r$ colors is seen. This gives the excluded equality $xy=L$. When $r=1$, color the whole of $B$ with one fresh color. For $a<L$ the same inequality gives $y\ge2$ directly. In either case the full $B$ class sees all $r$ colors since $ab>L$.

## The finite enumeration

Choose the first prime $a>15$ missing from $g=c-m$ and let $D$ be the product of its predecessors above 15. The positive gap has the form $Dt$ with $a\nmid t$. All interval-width and cutoff proofs in the [ratio-ten note](./README.md) apply with $K=15$. For the large-prime induction choose the first prime at which
$$
D>(K-1)\,8a^2\big((\pi(a-1)+1)2^{\pi(a-1)}+1\big).
$$
At $a=47$, $D=435{,}656{,}388{,}001$ and the width is $245{,}761$. The threshold increases by a factor less than 12 at each following prime and $D$ increases by at least 47. This proves $m>8a^2W$. For $a>K$ one has $b<Km/a\le(1-1/a)m<L$, since $a^2W+a<m$. The positive interval and prime-selection argument then applies unchanged.

For each remaining $m$, enumerate $t$ between the two ratio cutoffs, excluding multiples of $a$. The corresponding lower and upper bounds are $\lfloor 9m/D\rfloor+1$ and $\lfloor 14m/D\rfloor$. The count of nonmultiples of $a$ in every interval is checked independently against the case totals.

Many of those totals have a common certificate. Fix an anchor size $h$ and a positive value $r$. Put $L=m-1-r$. When $L$ has no prime factor at most $h$, take the largest prime $q\le (L-1)/h$. If $r\le q+1$, every total $c\equiv r+1\pmod h$ with
$$
m<c\le1+r+h\min(L-1,q^2)
$$
is covered by setting $b=(c-1-r)/h$, provided $b\ge1$. The tested totals are larger than $10m$, while $r<m$, so positivity follows. For fixed $m,h$ it suffices to retain the largest certified upper bound for each residue. An exact integer sieve supplies the least prime factor of $L$ and every needed prime predecessor.

The primary strata account for exactly 122,271,573 pairs. The program also recognizes the previously verified 2,598 explicit targets, their credited triangular families, and the prior result for $c\not\equiv m\pmod3$. A secondary search tries different anchor sizes on the remaining pairs. This leaves 419 pairs for the sharper product test above. Exactly 415 use the affine plane and four use a single fresh $B$ color. Direct validation checks each such witness by enumerating every $x\le a$ and, when needed, retesting primality. [Explicit targets](../../affine-grid/all-c-targets-2598.json) · [Symbolic families and credits, including @ordinarybob’s triangular offsets](../../affine-grid/symbolic-coverage.json) · [Unequal residue classes](../../modulo-three/README.md)

Run `node screen-bands.mjs` and compare its output to [verified-fifteen.json](./verified-fifteen.json). The complete source uses integer counting, trial primality and an exact finite sieve. The result is an author-side mathematical and computational proof.
