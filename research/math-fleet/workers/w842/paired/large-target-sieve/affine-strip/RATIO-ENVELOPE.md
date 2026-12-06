# Six near-ratio ranges for Erickson's exact-coloring problem

For each row of the table and every pair of integers $m,c$ satisfying the two columns, there is an exact $c$-edge-coloring of the countably infinite complete graph in which every infinite induced complete subgraph avoids palette size $m$.

| Target range | Total colors |
| --- | --- |
| $m\ge6{,}587$ | $m<c\le25m$ |
| $m\ge14{,}303$ | $m<c\le40m$ |
| $m\ge27{,}591$ | $m<c\le60m$ |
| $m\ge64{,}880$ | $m<c\le100m$ |
| $m\ge1{,}049{,}418$ | $m<c\le200m$ |
| $m\ge4{,}499{,}059$ | $m<c\le400m$ |

For $m\ge11{,}999{,}743$ the [preceding all-total theorem](PARTIAL-INTERVALS.md) supplies every $c>m$. Below that threshold, the intervals for each row begin at or above the lower threshold of the next larger ratio. This splice extends every line of the table to infinity. The [ratio-20 theorem](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/large-target-sieve/affine-strip/TWENTY.md) and the [different-residue theorem](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/modulo-three/README.md) supply two common parts of the argument. The latter records the prior congruence work of Stacey and Weidl, Ranđelović's cyclic-window construction and @ordinarybob's finite templates. This note uses the [affine-plane construction](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/large-target-sieve/field-directions.md) for the remaining cases.

## A divisor test for the anchor sizes

Fix $g=c-m>0$, an integer $a\ge2$, and a prime field order $q$. A row ending at $e$ includes every target $m$ from $z+2$ through $e$. Choose $e-q-2\le L\le z$ with $aq<L$ and $L\equiv-g\pmod a$. Write $d_a(L)$ for the greatest positive divisor of $L$ at most $a$, including 1. This witness works for every positive $g$ of that residue satisfying

$$
g\ \le\ \min\left(aq^2-L,\ \left\lfloor\frac{aL-1}{d_a(L)}\right\rfloor-L\right).
$$

Indeed, $b=(L+g)/a$ is integral, $q<b\le q^2$ and $r=m-1-L$ lies between 1 and $q+1$. Use $a$ anchors in one class and $b$ distinct points of the affine plane in a second. Give all interclass edges distinct colors and map the $q+1$ directions of the second class onto $r$ fresh colors. Use one additional shared color for every remaining edge, including every edge meeting the infinite tail. Since $b>q$, the full count is $1+ab+r=c$.

If an infinite subset with $x,y$ selected anchors in the two classes has $m$ colors, then $xy\ge L>aq$, so $y>q$. A subset of more than $q$ points determines every direction. Consequently $xy=L$. Now $x$ divides $L$ and $x\le a$, hence $x\le d_a(L)$. But $x b\le d_a(L)(L+g)/a<L$ by the second bound. This contradicts $xy=L$ and $y\le b$. The criterion allows small prime factors of $L$ and allows a composite anchor size $a$.

## Finite certificates

The [endpoint table](ratio-envelope.csv) has 6,250 rows. In a *rough* row the verifier uses one field $q$ and strikes every integer divisible by a prime at most the row's anchor bound. A surviving $L$ has $d_a(L)=1$ for each allowed $a$. The verifier checks $q^2\ge e$ and $aq<e-q-2$; the gap restriction $g<(a-1)(e-q-2)$ then ensures $b<L<e\le q^2$.

In a *divisor* row, each anchor size receives its own prime field order. Write $\Delta=e-z-2$. The tested anchor sizes extend from $\max(2,\lfloor K/2\rfloor)$ to $\min(4K,\lfloor(e-3)/(\Delta+1)\rfloor)$ for the row's ratio $K$. For each $a$, let $q$ be the largest prime at most $(e-3)/(a+1)$. The verifier tests each $L$ in the allowed interval and keeps the greatest upper gap bound for each residue. This collection need only cover $g>19(z+2)$, since smaller gaps already satisfy $c\le20m$.

After applying the different-residue theorem it is enough to test $g=3h$. In each gap interval take three distinct prime moduli and enumerate the CRT classes of $h$ missing their coverage at the interval's upper endpoint. For every actual $h$ in such a class some allowed modulus must certify $3h$. Distinct primes with all nonzero residues covered can also discharge the interval once their product exceeds its greatest $h$. Finite direct scanning covers any interval with fewer than three available prime moduli.

Run `node ratio-envelope.mjs` alongside `ratio-envelope.csv` and compare its JSON with [the recorded results](verified-ratio-envelope.json). Endpoint discovery used an upward multiples sieve for rough rows and updated the greatest divisor each time a new candidate divisor was admitted in a sharp row. The published verifier works backward through odd rough candidates and independently factors the sharp rows, forms all permitted divisors, and binary-searches the greatest one. It reconstructs CRT classes using idempotents and visits their representatives in decreasing order. Native Lean verification of the envelope remains open.
