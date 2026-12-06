# The nine-overlap graph and the available moment bounds

At a fixed point $z$, the 1,320 physical planes missing $z$ project to 13-subsets of a 66-point direction design. Join two distinct projected supports when their intersection has size nine. This graph is [triangle-free](nine-directions.md). It has at least 660 vertices, maximum degree at most 17, and its first three intersection moments alone allow an empty edge set. In fact a zero-edge candidate passes every two-point Johnson positivity condition.

## Multiplicity and degree

A projected support occurs at most twice. If three physical planes project onto the same thirteen directions, each direction supplies two possible physical endpoints and contributes a common point to at least one of the three plane pairs. Their pairwise intersections would contain at least thirteen common-point incidences. Distinct physical planes meet in at most three points, giving at most nine.

For one physical plane $P$, let $s$ denote its support intersection with the support of another physical plane; a second lift of the same support is included if present. Define $q$ to count the secant triples of $P$ whose local direction block has a second physical line over the same three directions. Then $0\le q\le26$. The four binomial moments, summed over the 1,319 other planes, are
\[
\sum 1=1319,\qquad \sum s=3367,\qquad
\sum\binom{s}{2}=3666,\qquad
\sum\binom{s}{3}=2106+12q.
\]
Indeed each of the thirteen directions is in 260 projections and each of the 78 direction pairs is in 48. The 260 nonline triples of $P$ are in eight projections each, one for each of the eight choices of their physical endpoints. These triples cannot lie in a direction block, so no lift is collinear or spans a root plane. Each of its 26 secant triples is in twelve projections for each physical line on that triple in the root plane. There are at most two such local lines, since local line multiplicities on two complementary triples of the same direction block add to two by inclusion-exclusion. A double may consist of lines sharing one endpoint or of disjoint lines with opposite endpoints. See [W102’s third-order projection proof](https://github.com/tharunekam/math-work/blob/d902b42dd18a2fd493498891af6423b884126a7e/research/lefttosolve/mo-460505/w102/TRIPLE-PROFILE.md). Removing $P$ gives the displayed moments.

The integer polynomial $s(s-2)(s-3)$ is nonnegative for every nonnegative integer $s$. Its sum is $4706+72q$, by the displayed moments. An intersection of size nine contributes 378 and an equal support contributes 1,430. Thus the number of distinct nine-neighbors is at most $\lfloor(4706+72q)/378\rfloor\le17$. Counting a repeated neighboring support with its physical multiplicity can only strengthen this bound.

## A two-point feasibility witness

For every integer $q$ from zero through 26, consider the following counts of other projections arranged by their intersection with $P$.

| Intersection size | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Count | $401-6q$ | $276+12q$ | 154 | $488-12q$ | $6q$ |

All other off-diagonal counts are zero. These five counts are nonnegative on the stated interval and reproduce the four moments exactly. Averaging over physical planes preserves the table with $q$ replaced by its mean. If $D(z)$ counts doubled triples of directions across the 143 root planes, this mean is $D(z)/55$. Each doubled triple supplies two local lines, each on twelve planes missing $z$. The two local STS(13) models have four or six doubled triples at each choice of root. This count includes both intersecting and disjoint pairs of local lines.

To test the complete Johnson two-point conditions, include the distinguished support itself at intersection 13. Let $a_s$ be the resulting average count. For $0\le j\le13$ put $S_j=\sum_s a_s\binom{s}{j}$. If these counts come from a family of 13-subsets of 66 points, its harmonic energies $e_l$ satisfy
\[
 S_j=\sum_{l=0}^j
 \binom{13-l}{j-l}\binom{66-j-l}{13-j}\,e_l,\qquad e_l\ge0.
\]
Here $e_l$ is the squared norm of the projection of the family indicator vector to harmonic level $l$, divided by family size. This diagonalization follows from the inclusion matrices between $j$-subsets and 13-subsets. For a harmonic function on $l$-subsets, summing its lifted values from 13-subsets down to $j$-subsets contributes $\binom{66-j-l}{13-j}$ by $l$th finite difference; lifting back contributes $\binom{13-l}{j-l}$. The Gram matrix entries count common $j$-subsets.

[Exact rational inversion](nine-direction-graph.cjs) gives strictly positive energies at levels zero and three through thirteen, and zero at levels one and two, for both $q=0$ and $q=26$. The table and the inversion are affine in $q$, so this holds for every intermediate real mean as well. The [native output](nine-direction-graph.json) records the endpoint fractions. This is an intersection-distribution feasibility certificate. It supplies no 1,320-plane construction. A contradiction from the triangle-free graph must use constraints beyond these two-point moments and Johnson positive semidefiniteness.

The [signed two-point refinement](signed-direction-moments.md) also separates the physical intersection sizes zero, one and three. Its average table passes all 105 signed harmonic positivity conditions for every physical root-profile mixture.
