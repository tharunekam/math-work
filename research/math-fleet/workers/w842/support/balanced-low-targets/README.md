# Erickson avoidance for the 23 targets from 1,565 through 1,587

For each integer $m$ from 1,565 through 1,587 and every $c>m$, there is an exact $c$-edge-coloring of the countably infinite complete graph in which every infinite induced clique avoids $m$ colors. Combining these 23 targets with the previous roster gives the consecutive range from 3 through 1,677. The argument below is a computational mathematical proof. Its verification program uses exact integers.

Use the [existing near and far ratio theorems and congruence construction](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/affine-grid/symbolic-coverage.json) for $c\le 25m$, $c\ge512m$ and $c\not\equiv m\pmod3$. The new calculation covers every remaining pair. The original construction and its antecedents, including the work of Stacey and Weidl and Ranđelović, are described in the [four-role construction](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle/alteration-proof.md) and the [balanced sampling argument](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle/balanced-six.md).

## Balanced supports at each finite order

Write $T(n)=n(n-1)/2$. Fix a tail shift $h\in\{2,3,4,5\}$, let $x=m-h$, and take $S,r$ such that $T(S-2)<x<T(S)$, $T(S-1)<x$ or $T(S-1)-x$ is odd, and $T(S)-2(r-1)>x$.

At order $n$, use four roles of $q=\lfloor n/4\rfloor$ labels each. The remaining anchors are padding. Choose support positions independently across roles by uniformly permuting $f$ copies of each label in each role. There are $M=fq$ positions. Each retained position identifies two opposite pairs of edges in its four vertices. The two pairs receive different colors. Delete one position per pair sharing a recolored edge and per $r$-tuple supported on at most $S$ vertices. The number of internal colors in any subset of $j$ anchors is then $T(j)-2e$, where $e$ is the number of retained positions it fully contains. Up to $S-2$ anchors give too few colors, and at $S-1$ the upper bound or parity excludes $x$. Every $S$-set has at least $T(S)-2(r-1)>x$ colors, a bound that persists under inclusion.

Use a fresh color for the tail and $h-1$ distinct attachment colors distributed surjectively over the four roles. Padding may use any one group. If all attachment colors occur, the shift is $h$. If any group is absent, each support lacks a vertex and the internal palette is rainbow. For each such possible shift $j=2,\ldots,h-1$, the verifier tests that $m-j$ is nontriangular. A subset wholly in the tail has one color. Thus any integer $e$ from zero through the certified capacity realizes exactly $T(n)-2e+h$ colors and avoids $m$.

### Expected deletions

Let $p=(f-1)/(M-1)$. The expected number of conflicting pairs is $\binom M2(2p-p^2)^2$. For $r$ fixed positions the selected slots in each role form a uniform unordered subset of $r$ slots. If $D$ counts four choices of such slot sets occupying at most $S$ labels in all, the expected number of dense position sets is $D/\binom Mr^3$.

A quick bound selects an $S$-set containing every occupied label. If its four role sizes are $s_i$, the number of compatible slot selections is the product of $\binom{fs_i}{r}$. The binomial sequence is log-concave in its top argument, so this product is maximized when the four sizes differ by at most one. Multiplication by $\binom{4q}{S}$ gives the first upper bound. For the exact alternative, if $A_t(k)$ counts ordered samples of $t$ different slots with $k$ used labels, then

$$
A_{t+1}(k)=(fk-t)A_t(k)+f(q-k+1)A_t(k-1).
$$

Divide $A_r(k)$ by $r!$, convolve the one-role counts twice to count four roles, and sum over total occupancy at most $S$. The verifier also checks that the one-role counts sum to $\binom Mr$. For either estimate, subtract the floor of the sum of the two expected losses from $M$. Integrality gives at least that many surviving positions in some sample, and deleting further survivors realizes every smaller support count.

## The remaining 1,995 pairs

The program takes the union of the attainable intervals separately for both parities, and checks every gap against the witness file. A witness must fill a previously unfilled pair. For 1,879 pairs it rechecks one of the [constant or ordered two-class constructions](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/large-target-sieve/affine-strip/TWENTY-FIVE.md). Each row gives its exact total, saturation threshold and divisor or arithmetic-progression exclusion. A prime-field witness is tested by trial division and the direction bound. A random-color witness is accepted only on the strict integer union bound. A monochromatic internal palette is checked separately.

The last 116 rows specify finite graphs from the homogeneous construction credited to @ordinarybob. For each of nine edge or attachment roles, a ternary digit chooses the background color, one role-specific color, or a private color for each edge or attachment. For a nonempty infinite tail and selected class sizes $i,j,k$, these roles have multiplicities $T(i),i,T(j),j,T(k),k,ij,ik,jk$. The verifier checks the full palette and all 2,474,410 possible class-size triples across the witnesses. The earlier literal graph verifier also repainted all 116 graphs in the discovery run.

The previous [explicit roster](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/affine-grid/all-c-targets-2656.json) and credited triangular offsets cover 1,588 through 1,677. The next target outside this combined range is 1,678.

Run `python3 -I verify.py` from this directory and compare stdout with [replay.json](replay.json). [Witnesses](witnesses.json) · [Verifier](verify.py)
