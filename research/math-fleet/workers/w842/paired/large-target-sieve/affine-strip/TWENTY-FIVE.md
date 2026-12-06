# Erickson avoidance through twenty-five times the target

For all integers $m\ge3$ and $m<c\le25m$, there is an exact $c$-edge-coloring of the countably infinite complete graph such that every infinite induced complete subgraph avoids palette size $m$.

The [ratio envelope](RATIO-ENVELOPE.md) gives this conclusion for $m\ge6{,}587$. The [established all-total range](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle/balanced-range-1564.md) includes every $3\le m\le1{,}564$. In between, the [ratio-20 result](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/large-target-sieve/affine-strip/TWENTY.md) supplies $c\le20m$ and the [different-residue construction](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/modulo-three/README.md) supplies $c\not\equiv m\pmod3$. The finite interval $1{,}565\le m\le6{,}586,\ 20m<c\le25m$ contains 102,335,805 integer pairs before applying these reductions.

## Simultaneous divisor and field certificates

For each of 278 successive target intervals, the verifier applies the [largest-divisor test](RATIO-ENVELOPE.md). It uses anchor sizes from 12 through at most 150 and chooses the prime field separately for each size. For every gap $g=c-m$ divisible by three, it tests all available moduli against the actual value of $g$. It then checks the original target endpoints when forming individual residual pairs. This covers 1,648,618 of 1,659,335 interval-gap combinations. The other 10,717 give 108,358 individual pairs. Previously certified all-total targets account for 74,270 of them. The verifier reads the [2,598-target roster](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/affine-grid/all-c-targets-2598.json) and applies the documented [triangular families](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/affine-grid/symbolic-coverage.json), including @ordinarybob's offsets 0 through 3 at orders at least four.

The remaining 34,088 pairs admit the following finite constructions. All use two finite anchor classes $A,B$ and a countably infinite tail. An infinite subset selects $x,y$ anchors from the respective classes and contains infinitely many tail vertices.

## Up to four constant colors

Assign one color to each edge role from the list consisting of tail–tail, $A$–tail, $B$–tail and $A$–$A$. Use exactly $h$ different colors on those roles, where $1\le h\le4$. Color the $A$–$B$ edges privately. The internal $B$ palette uses $r$ fresh colors. Write $a=|A|$, $b=|B|$, $L=m-h-r$ and $\ell=\lceil L/a\rceil$. The certificate checks

$$
c=h+ab+r,\quad 2\le a,b<L,\quad
\ell\le b,\quad \text{and}\quad x\mid L,\ 1\le x\le a\ \Longrightarrow\ L/x>b.
$$

The $B$ palette is chosen so that every subset of size at least $\ell$ sees all $r$ colors. A subset attaining $m$ would give $xy\ge L$ even if it saw all $h$ constant colors. Thus $x,y\ge2$ and $y\ge\ell$. All four constant roles are present, as are all $r$ internal colors. This forces $xy=L$, contrary to the divisor test.

Three choices of $B$ palette suffice. With $r=1$, assign the same color to all $B$ edges, requiring $\ell\ge2$. For a prime $q<\ell$ with $q<b\le q^2$ and $r\le q+1$, use $b$ points of the affine plane of order $q$ and map the directions onto $r$ colors. Every set larger than $q$ determines all directions. The third choice independently colors every $B$ edge uniformly with one of $r$ colors. The sufficient union bound for some coloring to work is

$$
\binom b\ell\, r(r-1)^{\binom\ell2}<r^{\binom\ell2}.
$$

It counts all $\ell$-subsets and all colors they might omit. Larger subsets contain an $\ell$-subset. The verifier replays this strict inequality with integers for every selection by the random method. Summed over $h=1,2,3,4$, the constant-role constructions leave 7,530 pairs.

## Ordered attachments

The next construction keeps one baseline tail color and private colors on all $A$–$B$ edges. The different roles use disjoint sets of extra colors. For an attachment role, $t(x)$ may be 0, $\mathbf1_{x>0}$, or $x$. These choices correspond to using the baseline, one extra shared color, or a different color for each selected anchor. The $A$-internal role may use the baseline, one extra color when $x\ge2$, or $\max(0,x-1)$ extra colors. For the last option, order $A$ and color an edge by its smaller endpoint. In any selected $x$-set every anchor except its largest occurs as such an endpoint. Let $f$ describe this internal role and $t_A,t_B$ the two attachment roles. Outside the $B$-internal edges the exact count is

$$
U(x,y)=1+f(x)+t_A(x)+t_B(y)+xy.
$$

The full certificate checks $U(a,b)+r=c$ and $U(a,\ell-1)+r<m$. Monotonicity of $U$ reduces every possible target occurrence to $y\ge\ell$. One of the preceding three constructions then forces all $r$ internal colors. For fixed $x$, $U(x,y)+r$ is an arithmetic progression in $y\ge\ell$ with common difference $x$ or $x+1$. The verifier tests every $0\le x\le a$ and rules out $m$ in the progression for $\ell\le y\le b$. The formula also applies directly to $x=0,1$. This accounts for 7,185 pairs, comprising 1,642 one-color constructions, 5,525 affine planes and 18 exact random certificates.

## Direct finite graph replay

The remaining 345 pairs are listed in [graphs-25.json](graphs-25.json). There are 337 ordinary and eight ordered graphs. The ordinary templates follow @ordinarybob's homogeneous construction. Their [literal checker](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/bounded-nine-model.mjs) assigns the edge and attachment colors and counts the palette at every class-prefix occupancy. The [ordered checker](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/ordered-endpoints/ordered-endpoints.mjs) also verifies the independent cardinality formula for every occupancy; smaller-endpoint colors depend in count only on the size of the selected subset. The different-residue and probabilistic background is discussed in the cited worker sources, crediting Stacey and Weidl and Ranđelović.

Run `node twenty-five.mjs` beside the graph data and compare the output with [verified-twenty-five.json](verified-twenty-five.json). The program reconstructs the 278 intervals, credited targets and both arithmetic searches, independently checks every selected parameter, then rejects duplicate, extra or missing graph rows. The receipts record the number of literal edges and palettes checked. This theorem currently has a mathematical proof with reproducible integer and graph verification. Native Lean verification remains open.
