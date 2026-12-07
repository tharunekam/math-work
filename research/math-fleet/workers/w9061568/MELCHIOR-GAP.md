# A strict asymptotic gap in the Melchior bound for four-point lines

There is an absolute $c>0$ such that every sufficiently large five-free set of $n$ points in the real projective plane determines at most $(1/14-c)n^2$ four-point lines. The argument below establishes existence of $c$. The full $o(n^2)$ estimate in Erdős 101 remains open here. Projective duality turns the point set into $n$ real lines with at most four through a point. A point of multiplicity $r$ then corresponds to a line containing $r$ of the original points.

## Counting the defective chambers

Write $t_i$ for the number of vertices of multiplicity $i$ and $p_j$ for the number of chambers of boundary length $j$. Work with $n$ sufficiently large that each line has at least three distinct intersection points. In fact, each line has at least $(n-1)/3$ such points. The arrangement gives a cell decomposition of the real projective plane. With $V,E,F$ the number of vertices, edges and chambers, Euler's relation and the usual incidence counts give
$$
 E=2t_2+3t_3+4t_4,\quad F=1+t_2+2t_3+3t_4,\qquad
 D:=\sum_{j\ge4}(j-3)p_j=2E-3F=t_2-t_4-3.
$$
The number of nontriangular faces is at most $D$, and their total number of boundary edges is at most $4D$.

An edge joining two double vertices must border a nontriangular face. Indeed, let that edge join $P$ and $Q$ on a line $l$, and let $a,b$ be the other arrangement lines through $P,Q$, respectively. If both adjacent faces were triangles, both third vertices would equal $a\cap b$. The triangles use the two different outgoing rays of $a$ at $P$, forcing both arcs from $P$ along $a$ to reach $a\cap b$ as their next vertex. A projective line containing at least three distinct arrangement vertices cannot have that property. Thus there are at most $4D$ triangular faces having two or more double vertices: assign one of their double-to-double edges to each, and the opposite face is nontriangular.

Write $T_j$ for the number of triangular faces with exactly $j$ double corners. There are $4t_2$ double corners in total, with at most $4D$ on nontriangular faces. Hence
$$
 T_0\le F-4t_2+4D+T_2+2T_3\le 2t_3+9D.
$$
Also $T_2+T_3\le4D$, and at most $6t_3$ triangular faces are incident with a triple vertex. Call a chamber regular when its three multiplicities are $2,4,4$. The sum of boundary lengths of all other chambers is at most $43D+24t_3$: the nontriangles contribute $4D$, and the irregular triangles contribute at most $3(13D+8t_3)$.

## From a regular neighborhood to a straight grid

Use the chamber graph, joining chambers along shared edges. For fixed radius $R$, the number of chambers at graph distance at most $R$ from some irregular chamber is $O_R(D+t_3)$. To count them, take a shortest path beginning at its last irregular chamber. The first edge has at most the total irregular boundary length choices, and the subsequent regular chambers have degree three.

We describe why a sufficiently large but fixed entirely regular chamber neighborhood contains the incidence pattern of any preassigned finite part of the Euclidean tiling by unit squares with both diagonals drawn. The corners of that tiling have multiplicity four. Its square centers have multiplicity two, and its chambers are congruent right isosceles triangles. Give every regular arrangement chamber this model triangle, with angle $\pi/2$ at its double vertex. Along any edge shared with a regular neighbor, edge lengths match, since the endpoint multiplicities determine whether it is a leg or a hypotenuse. Around a vertex whose full star is regular, four right angles or eight angles of $\pi/4$ fit exactly.

For specificity, place one model triangle on the central chamber, respecting its vertex types. Transport this incidence-preserving identification along any finite walk of adjacent model triangles by crossing the corresponding edge into the unique neighboring arrangement chamber. An immediate backtrack preserves the identification. Traversing a full circuit around a model vertex also returns to the same identification whenever the image star is regular, since the cyclic orders and four or eight incident sectors agree. In the infinite model tiling the dual cell complex is a cellulation of the plane; its two-cells are exactly those circuits around vertices. Thus any closed gallery in the model contracts by finitely many backtracks and full-star relations. Given a prescribed finite model patch, select one gallery from the base to every chamber of the patch. For each pair of adjacent chambers, also choose a finite contraction of the loop formed by their two galleries and the intervening edge. There are finitely many selected walks and homotopies. Choose $R$ larger than every intermediate gallery length plus eight. All transports and full-star relations used are valid inside a regular $R$-neighborhood. They produce a locally incidence-preserving map from the prescribed patch to the arrangement. By using one additional layer of model triangles, the map preserves complete stars at all desired grid vertices. No assumption on the global topology of the neighborhood is needed.

A straight chain of model edges along a line continues into a straight arrangement line. Indeed the two opposite edge germs at a multiplicity-$r$ vertex are separated by $r$ positions in the cyclic order, which identifies exactly the two germs of the same arrangement line. For a fixed model segment of length at most $B$ in edges, its consecutive image vertices are distinct once $(n-1)/3>B$. The image follows a projective line cyclically without backtracking, and no such line has fewer than $(n-1)/3$ vertices. Two model lines of the same direction in a fixed finite list therefore have distinct arrangement images: include in the patch a fixed transversal crossing every listed line of that direction and apply the preceding segment bound. Two of different directions have distinct images because the patch can be chosen to include their intersection and its full star. All these extensions of the prescribed patch are finite. This argument rules out identifications that could matter for the grid even when a larger neighborhood in the chamber surface wraps around.

## A fixed grid that cannot be drawn

In the model, take verticals $x=i$ for $-2\le i\le2$, horizontals $y=j$ for $-12\le j\le-1$, and the negative-slope diagonals $x+y=-k$ for $1\le k\le12$. Include also positive-slope diagonals $y-x=-k$ over that same range. In forming the finite list for the preceding paragraph, temporarily add every fourth-direction line through a prescribed triangular-grid concurrence, including those whose indices lie outside these ranges. Include their pairwise intersections for different directions and a common transversal for each parallel family. A single finite square patch with one extra layer contains all required segments and stars.

The first three designated line families meet Green and Tao's triangular-grid conditions with index sum zero. At each prescribed intersection the fourth direction is distinct from every line in these three lists, and exactly four arrangement lines meet there, so no extra line in these lists passes through it. On each common model line, distinct prescribed intersections stay distinct by the nonwrapping segment bound. Therefore Definition 4.2 and Lemma 4.4 of Green and Tao place the 29 distinct dual points on a real cubic $C_-$. The lemma allows exactly these intervals with $m=12$ and $i_-=-2,i_+=2$. See [Green and Tao, *On sets defining few ordinary lines*, §4](https://arxiv.org/pdf/1208.4714).

The cubic is geometrically irreducible. Three complex lines contain at most twelve of the 29 real dual points, since each line contains at most four. In a factorization into a line and an irreducible conic, every real collinear triple of these points must contain a point of the line factor, by Bézout with the conic. Take
$$
 i=-2,-1,0,1,2,\qquad j=-8+i,\qquad k=8-2i .
$$
The five corresponding triples have disjoint sets of dual points, forcing at least five points on the line factor. This excludes every reducible complex cubic, including repeated factors.

Now reverse just the indexing of the vertical family, taking $x=-i$. With the same horizontals and the positive-slope diagonals $y-x=-k$, the identical argument gives a second geometrically irreducible cubic $C_+$. The two cubics share all five vertical and twelve horizontal dual points. Bézout forces $C_-=C_+$. At the lattice point $(0,-5)$ the chosen vertical, horizontal and both chosen diagonals meet. Their four distinct duals are collinear on this irreducible cubic, contradicting Bézout. Thus this fixed patch cannot occur for all sufficiently large $n$.

## The gap

Use the radius chosen for the forbidden patch. Every chamber must lie within that radius of some irregular chamber. Hence $F\le C_R(D+t_3)$ for an absolute constant $C_R$. Since $F\ge3t_4$ and every pair of lines meets at exactly one vertex,
$$
 \binom n2=t_2+3t_3+6t_4
 =7t_4+3+D+3t_3
 \ge (7+3/C_R)t_4+3.
$$
This gives the asserted strict upper bound on the limiting quadratic coefficient. The input beyond elementary projective arrangement topology and Bézout is Green–Tao's finite triangular-grid cubic lemma. No concentration conjecture or unproved classification of simplicial arrangements enters this deduction.
