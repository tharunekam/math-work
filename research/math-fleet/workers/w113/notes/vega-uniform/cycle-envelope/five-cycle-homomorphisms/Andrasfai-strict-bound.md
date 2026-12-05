# A strict sparse-half bound on the eight-vertex Andrásfai graph

Let $F_3$ have vertices $\mathbb Z/8$, with edges at clockwise differences $3,4,5$. Give them nonnegative real weights $a_i$ of total one and let $\delta=\min_i a_i$. For a real half $0\le x_i\le a_i$, $\sum_i x_i=1/2$, sum the products $x_i x_j$ once per edge. The minimum $m$ satisfies

$$
m\le\frac{(2-\delta)^2}{200}
=\frac1{50}-\frac{\delta(4-\delta)}{200}.
$$

In particular, every weighting positive on all eight vertices gives strict inequality. Bedenknecht, Mota, Reiher and Schacht proved the $1/50$ upper bound for the whole family of Andrásfai graphs. The elementary specialization here gives an explicit positive-weight deficit and a half supported on four consecutive vertices. [Bedenknecht et al., Theorem 1.2](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)

## Two linear identities

All subscripts below are modulo eight. Define

$$
B_i=a_i+a_{i+1}+a_{i+2}+a_{i+3},\quad
L_i=a_i+2a_{i+1}+2a_{i+2},\quad
R_i=a_{i+3}+2a_{i+1}+2a_{i+2}.
$$

Choose one block of mass at least $1/2$ from each opposite pair, since $B_i+B_{i+4}=1$. The 16 choices are the eight cyclic shifts of $\{0,1,2,3\}$ and the eight shifts of $\{0,2,3,5\}$. The two lists are disjoint. In the first orientation the identity

$$
6L_0+3L_1+2L_2+5R_2=6B_0+9B_1+5B_2
$$

gives a selected linear form of value at least $5/8$. This is at least $(3+\delta)/5$ because $\delta\le1/8$. In the second orientation,

$$
3L_0+2R_2+2L_3+3R_5=6\sum_i a_i+2a_4.
$$

One of these four forms is at least $(3+a_4)/5$. In either orientation we have a high block and an endpoint form $U\ge(3+\delta)/5$.

If the corresponding endpoint triple carries at least $1/2$, scale its three capacities to total $1/2$. The triple is independent. Otherwise, for $U=L_i$, fill the first three vertices of the block. Their remaining half-mass $r=1/2-a_i-a_{i+1}-a_{i+2}$ fits in the fourth vertex because $B_i\ge1/2$. The only edge on the four vertices joins the endpoints, so the cost is $a_i r$. The identity

$$
(1-L_i)^2-8a_i r=(a_i-2r)^2
$$

bounds that cost by $(1-L_i)^2/8$. Here $1-L_i=a_i+2r\ge0$. For $U=R_i$ fill the triple in the reverse direction. We have $0\le1-U\le(2-\delta)/5$, which proves the bound.

## The original 13-vertex graph

A class-preserving lift of a quotient half takes the same proportion of each original weight in a class. It preserves mass and coordinate bounds. Every original edge maps to a quotient edge and every product is nonnegative, so the original energy is at most the quotient energy. Apply the bound above with the eight class masses of any of the 27 original certified maps into $F_3$.

If the positive support maps into a proper subgraph of $F_3$, it already maps into $C_5$. To see this, rotate a missing vertex to 4. The images of $0,1,2,3,5,6,7$ can respectively be taken as $0,2,2,4,1,3,3$ in cyclic order on $C_5$. Conversely, for a support that maps to $F_3$ and has no $C_5$ map, every $F_3$ map uses all eight classes. Each carries at least the smallest positive original weight $\alpha$. On each such support we obtain

$$
m(w)\le \frac1{50}-\frac{\alpha(4-\alpha)}{200}.
$$

The original map tables give 8,072 $F_3$-mappable supports, including 7,638 $C_5$-mappable supports and 434 further supports. All 434 now have a strict bound at every positive weighting of their exact support. The earlier classification on $C_5$-mappable supports therefore extends to all 8,072. Equality occurs precisely on complete induced blow-ups of $C_5$ with each class carrying mass $1/5$. The 324 possible positive supports form the 42 previously recorded maximal products of balanced class simplices and their relevant boundaries. There are 120 original supports to which no $F_3$ map applies.

## Missing-edge deficit for any $C_5$-mappable support

Let $a_0,\ldots,a_4$ be the consecutive quotient class masses and $s_i=a_i+a_{i+2}$. If $s_i\ge1/2$, the independent pair supports a zero-cost half. In the remaining chamber every class has positive mass, since $a_{i+4}=1-s_i-s_{i+1}>0$. For each adjacent class pair $e=\{u,v\}$ let $\rho_e$ be the weighted density of original edges across that pair, i.e. the sum of their capacity products divided by $a_u a_v$. Write $H(\rho)$ for the harmonic mean of these five densities, taken to be zero if any density is zero. Then

$$
m(w)\le H(\rho)\left[\frac1{50}-\frac1{10}\sum_{i=0}^4(s_i-2/5)^2\right].
$$

Indeed, fill the independent pair $i,i+2$, then put $1/2-s_i$ in either of the two classes adjacent to just one filled class. Both allocations fit because every independent pair has mass less than $1/2$. Lift proportionally inside each class. Each of the ten resulting halves has original cost $c\rho_e$, where $c$ is its quotient cost and $e$ its sole occupied quotient edge. Each edge occurs exactly twice. If $\rho_e=0$ one of these witnesses costs zero. Otherwise $m(w)/\rho_e\le c$. The average of the ten quotient costs is $\frac1{10}\sum_i (1/2-s_i)s_i$. Using $\sum_i s_i=2$ yields the displayed identity and bound.

For a positive support with no complete five-cycle blow-up structure, any map onto $C_5$ misses at least one required edge. Its endpoint weights are at least $\alpha$, while $a_u a_v\le1/4$. The arithmetic mean of the five densities is at most $1-4\alpha^2/5$, and the harmonic mean is no larger. Including the zero-cost chamber gives the following single bound for every such support among all 8,072:

$$
m(w)\le \frac1{50}-\frac{2\alpha^2}{125}.
$$

On the 434 $F_3$-only supports this follows from the stronger linear-order deficit above using $\alpha\le1/8$. On a support mapped to a proper subgraph of $C_5$, bipartiteness gives cost zero. The bound also covers the empty-density and heavy-pair cases. The 7,747 nonempty mapped supports outside the 324 equality-support types are covered.

Run the adjacent integer verifier against the registered 13-vertex adjacency table. It checks the two vector identities, all 16 transversals, all 27 maps, the deletion map, every original support, and actual four-block half bounds on the full eight-class grids of total weights 8, 10, 12 and 16.
