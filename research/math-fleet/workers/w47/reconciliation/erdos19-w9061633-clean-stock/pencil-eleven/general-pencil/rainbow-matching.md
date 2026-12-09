# Exact colorings for every completed three-point pencil

Let a pencil have $m$ distinct three-point lines through a common hub. Assume the two non-hub tips of different pencil lines are disjoint. Complete the family by adjoining every uncovered pair of points. For every integer $m\geq3$, the resulting linear family has chromatic number $2m-1$.

The construction extends the eleven-color certificate for the six-spoke case. A tip lies on its three-point line and on one pair with each of the $2m-2$ tips from other spokes. Its star therefore has $2m-1$ lines and forces the lower bound.

## A cyclic one-factorization

Put $q=2m-1$. Label the tips by the residues modulo $q$ and one extra symbol $\infty$. Color a pair of finite tips $a,b$ by $a+b\pmod q$, and color $\{\infty,a\}$ by $2a\pmod q$.

At a finite tip $a$, its finite partners give all residues except $2a$. The pair with infinity supplies that color. At infinity multiplication by two permutes the residues because $q$ is odd. Thus each color class is a perfect matching of the $2m$ tips.

It suffices to choose a perfect matching whose $m$ edges have distinct colors. After assigning each original spoke's tips to one of these edges, adjoining the common hub to precisely those edges preserves the coloring. Every remaining edge is an uncovered two-point line.

## Odd numbers of spokes

For odd $m\geq3$, choose the edge $\{\infty,0\}$ and the $m-1$ edges

$$
  \{i,m-1+i\},\qquad 1\leq i\leq m-1.
$$

These edges partition the tips. The first edge has color zero. The other colors are $2i+m-1\pmod{2m-1}$, which are distinct because multiplication by two is injective modulo the odd modulus. A zero color would require $2i+m-1=2m-1$, or $2i=m$, which contradicts oddness of $m$. The sum lies strictly between zero and twice the modulus, so this accounts for every possible zero residue.

## Even numbers of spokes

Write $m=2k$ with $k\geq3$. Start with the preceding matching. Cycle the upper partners of the three lower tips $k,k+1,k+2$. The three changed edges are

$$
  \{k,3k\},\quad
  \{k+1,3k+1\},\quad
  \{k+2,3k-1\}.
$$

Their colors modulo $4k-1$ are respectively $1,3,2$. The edge $\{\infty,0\}$ has color zero.

For every remaining lower index $1\leq i<k$, the color is the odd integer $2i+2k-1$, lying between $2k+1$ and $4k-3$. For every remaining index $k+3\leq i\leq2k-1$, the color is the even integer $2i-2k$, lying between $6$ and $2k-2$. Each range is injective in $i$. The two ranges are disjoint and avoid zero, one, two and three. The complete matching is rainbow.

When $m=4$, use

$$
  \{\infty,0\},\quad\{1,3\},\quad\{2,6\},\quad\{4,5\}
$$

modulo seven. The colors are $0,4,1,2$.

## Consequences for the six-spoke case

For $m=6$, the construction gives the tip pairs

$$
 (\infty,0),\ (1,6),\ (2,7),\ (3,9),\ (4,10),\ (5,8).
$$

Their eleven-color residues are $0,7,9,1,3,2$. There are $m(2m-1)$ lines in the completed family and exactly $m$ lines in each color class. The $m$ classes containing a spoke cover every point, and the other $m-1$ classes cover every tip.

The single-spoke completion has one line and chromatic number one. With two spokes, each of the four cross pairs meets both triples, and the cross pairs form a four-cycle under intersection. The two intersecting triples require two colors and the cross pairs require two further colors, giving chromatic number four.

## Source and verification

The accompanying RoundRobin.lean supplies the cyclic coloring, explicit odd-spoke and even-spoke matchings, the four-spoke finite case, perfect-matching coverage and disjointness, and the rainbow property. Its uniform existence theorem covers every spoke count except two. It also proves proper coloring of all completed-pencil intersections and the matching tip-star lower bound. The two-spoke exception has a separate four-color construction and a four-line clique lower bound. All 24 public theorem audits await native elaboration. The all-$m$ construction is independently implemented by check.cjs.

The exact saved JavaScript replay checks 2,000,997 distinguished pairs over $3\leq m\leq2000$, every incident color at 10,302 tips over $1\leq m\leq101$, and 1,355,787 pairs of completed lines over $3\leq m\leq20$. Running node check.cjs reproduces replay.json.

This supplementary construction accompanies the exact eleven-color certificate in the parent pencil-eleven directory.
