# Matchings in translate intersections and towers of translated facets

Let $A$ be a spanning subgraph of the binary cube $Q_m$. Write
$A^t$ for translation by $t$, $J_t(A)=A\cap A^t$, and

$$
  \sigma_t(A)=\frac{\alpha(J_t(A))}{2^m}-\frac12 .
$$

Here $\alpha$ and $\nu$ are the independence and matching numbers.
Every cube subgraph is bipartite with equal color classes when $m\ge1$,
so $0\le\sigma_t(A)\le1/2$ by König's theorem.

## Arbitrarily chosen translations in an infinite tower

Start with any finite square-free $A_m\subseteq Q_m$, $m\ge1$.
At each stage form $A_{j+1}$ with lower facet $A_j$, upper facet
$A_j^{t_j}$, and vertical edges at $T_j\subseteq Q_j$. The
translation $t_j$ can use any of the first $j$ coordinates. Require
only that $T_j$ be independent in $J_{t_j}(A_j)$, the exact condition
for avoiding a mixed square. Set $p_j=|T_j|/2^j$.

**Theorem.** For every such infinite tower,

$$
 \limsup_{j\to\infty}p_j\le\tfrac12, \qquad
 \limsup_{n\to\infty}\frac{e(A_n)}{n2^{n-1}}\le\tfrac12 .
$$

The quantifier is over nested towers starting from a fixed finite graph.
The translation and the independent set can depend on every previous
choice. The theorem concerns a specified infinite tower. The argument
does not furnish a uniform rate over finite towers or apply to two
arbitrary unrelated facets.

### Common edges in descendants of one anchored graph

Fix a stage $a\ge m$. Define linear maps
$P_j:Q_j\longrightarrow Q_a$, starting with $P_a=\mathrm{id}$, by

$$
 P_{j+1}(x,b)=P_j(x)+bP_j(t_j).
$$

All additions of vertices are XOR. These maps fix the first $a$
coordinate vectors. In every facet obtained by fixing the last $j-a$
bits, the edges in the first $a$ directions of $A_j$ form a
translated copy of $A_a$. More precisely, an edge in those directions
belongs to $A_j$ exactly when its projection by $P_j$ belongs to
$A_a$. This follows by induction from the two facet definitions.

For $u\in Q_a$, let $F_j(u)$ consist of the first-$a$-direction
edges projecting into $J_u(A_a)$. It is the disjoint union of
$2^{j-a}$ copies of that graph. For every $s\in Q_j$ with
$P_j(s)=u$, the restriction of $J_s(A_j)$ to the first $a$
directions is exactly $F_j(u)$. Consequently

$$
  \sigma_s(A_j)\le\sigma_u(A_a).                                      \tag{1}
$$

Translation by $v\in Q_j$ fixes $F_j(u)$ as a graph whenever
$P_j(v)\in\{0,u\}$: on the anchor it translates $J_u(A_a)$
by either zero or $u$, and $J_u(A_a)^u=J_u(A_a)$. These statements
include $u=0$.

### A gain reduces the bound for an entire class of translations

At stage $j\ge a$, abbreviate $P=P_j$, $t=t_j$, $u=P(t)$,
$T=T_j$, $N=2^j$, and $F=F_j(u)$. For **every**
$r=(s,b)\in Q_{j+1}$ with $P_{j+1}(r)=u$, we have

$$
 \sigma_r(A_{j+1})\le\sigma_u(A_a)-(p_j-1/2).                          \tag{2}
$$

Indeed, $P(s)=(1+b)u\in\{0,u\}$. Both facets of
$J_r(A_{j+1})$ contain the same $F$ in their first $a$
directions. In the lower facet this follows from the anchored edge
description. In the upper facet the base projections are offset by $u$,
which fixes $J_u(A_a)$. The new-direction rungs are exactly at
$T\cap(T+s)$, for either $b$. We have $F\subseteq J_t(A_j)$,
so $T$ is independent in $F$. By the invariance above, $T+s$
is independent in the same $F$.

Fix a maximum matching of $F$ and write $U$ for its unmatched
vertices. Every independent set $I$ contains at most one vertex from
each matching edge. Thus

$$
  |U\setminus I|\le N-2\nu(F)-(|I|-\nu(F))
                 =\alpha(F)-|I|.
$$

For $I=T,T+s$, this bound is $d=\alpha(F)-|T|\ge0$.
Place the matching in each facet of $J_r(A_{j+1})$ and use the rungs
at $U\cap T\cap(T+s)$. The two exceptional sets have union of size
at most $2d$, leaving at most $4d$ unmatched vertices in the
double cube. Hence $\alpha(J_r(A_{j+1}))\le N+2d$. Since
$\alpha(F)/N=\alpha(J_u(A_a))/2^a$, dividing by $2N$ gives (2).

### Finite descent across successive anchor dimensions

Fix $\varepsilon>0$ and suppose infinitely many stages have
$p_j\ge1/2+\varepsilon$. At the original anchor $a=m$ there
are finitely many values $u=P_j(t_j)$. Some value occurs at
infinitely many of these stages. Select a first such stage $j$ and
reanchor at $a'=j+1$. Every vector $w\in Q_{a'}$ projecting
to that $u$ has $\sigma_w(A_{a'})\le\sigma_u(A_a)-\varepsilon$
by (2).

For a later stage $k\ge a'$, the map to $Q_a$ is the composite
of the new map to $Q_{a'}$ and $P_{a'}:Q_{a'}\to Q_a$.
Both sides satisfy the same recursion and agree at $a'$.
The infinitely many later selected stages therefore take only finitely
many new anchor values above $u$. One such $w$ occurs infinitely
often. Repeat the argument with anchor $a'$, class $w$, and that
infinite subsequence. At each repetition the selected anchor surplus
decreases by at least $\varepsilon$. It started at most $1/2$
and stays nonnegative, a contradiction after finitely many repetitions.

Thus for each $\varepsilon>0$ only finitely many stages exceed
one half by at least $\varepsilon$. Finally,

$$
 n\rho(A_n)=m\rho(A_m)+\sum_{j=m}^{n-1}p_j
$$

by direct edge counting. The density conclusion follows by averaging.
When crossings are chosen to maximize their size at every stage,
$p_j\ge1/2$ by bipartiteness, so both limits exist and equal one half.

## Summable errors between the two facets

The same conclusions for $p_j$ and the edge density hold when the upper
facet is an arbitrary $B_j$ and there are translations $t_j$ with

$$
 \delta_j=\frac{|E(B_j)\mathbin{\triangle}E(A_j^{t_j})|}{2^j},
 \qquad \sum_{j=m}^{\infty}\delta_j<\infty .
$$

Assume $A_{j+1}$ remains square-free, so $T_j$ is independent in
$A_j\cap B_j$. The normalization counts changed edges per vertex of the
lower facet. Keep the projection maps from the exact proof, using the
chosen translations.

Fix an anchor $a$. On the first $a$ directions of $Q_j$, let $G_j$
be the graph pulled back from $A_a$ by $P_j$. Its edge set differs from
the same directions of $A_j$ in at most $D_j2^j$ edges, where

$$
 D_j=\tfrac12\sum_{k=a}^{j-1}\delta_k.
$$

This holds with equality zero at the anchor. For the next dimension
the two facets accumulate at most $2D_j2^j+\delta_j2^j$ errors,
which proves the inductive bound. For any translate $s$ with
$P_j(s)=u$, the first-$a$-direction intersection differs from
$F_j(u)=G_j\cap G_j^s$ in at most $2D_j2^j$ edges. This estimate
counts the errors of the two intersected graphs separately.

Keep the notation $t,u,T,F,N$ of (2). Since $T$ is independent in
$A_j\cap B_j$, the number $e_F(T)$ of edges induced by $T$ in $F$ is
at most $(2D_j+\delta_j)N$. Indeed each such edge is missing from at
least one of $A_j$ and $B_j$. The first graph differs from $G_j$ on at
most $D_jN$ relevant edges, and the second differs from $G_j^t$ on at
most $(D_j+\delta_j)N$. The graph $F$ still has its exact translation
invariance, so $e_F(T+s)=e_F(T)$ for the $s$ in (2).

For any set $I$, independent or otherwise, a maximum matching of $F$
uses at most $\nu(F)+e_F(I)$ vertices of $I$. Thus the unmatched set
$U$ satisfies $|U\setminus I|\le\alpha(F)-|I|+e_F(I)$. Applying this
to $T$ and $T+s$ adds at most $2e_F(T)$ to the number of missing rungs
in the construction of (2). In the graph consisting of the two ideal
copies of $F$ and the actual rungs, the resulting bound on the
independence number is $N+2(\alpha(F)-|T|+e_F(T))$.
The ideal edges in the two facets are exactly the first-$a$-direction
part of $F_{j+1}(u)$. At most $2D_{j+1}(2N)$ of those edges can be
missing from the true intersection. Dropping a missing matching edge
costs one in matching size, hence adds at most one to the upper bound
on the independence number. Dividing by $2N$ gives

$$
 \sigma_r(A_{j+1})
 \le \sigma_u(A_a)-(p_j-1/2)
       +(2D_j+\delta_j)+2D_{j+1}
 = \sigma_u(A_a)-(p_j-1/2)+2\sum_{k=a}^{j}\delta_k
$$

for every $r$ projecting to $u$. If infinitely many stages had gain
at least $\varepsilon$, choose an anchor with remaining error sum less
than $\varepsilon/4$. Every step of the finite descent would decrease
the selected surplus by at least $\varepsilon/2$. This gives the same
contradiction as before. In the edge-count recurrence each summand now
has the additional term $(e(B_j)-e(A_j))/2^j$, whose absolute value
is at most $\delta_j$. Summability makes its contribution to the average
tend to zero. With maximum legal crossing sets, the parity classes
still ensure $p_j\ge 1/2$, so the density then converges to $1/2$.

## Exact formula for a single coordinate flip

Fix coordinate $i$ of $A\subseteq Q_m$, and let $N=2^{m-1}$.
Identify its two facets with the same set of $N$ sites. Denote their
intersection by $K$, the set of crossing sites by $T$, and the
other sites by $C$. Put

$$
 q=\max_{M\text{ matching in }K}|C\cap V(M)|.
$$

Then $\alpha(J_{e_i}(A))=N+|C|-q$. Indeed the intersection consists
of two identical horizontal copies of $K$ and rungs exactly at $T$.
Every matching leaves at least $|C|-q$ sites of $C$ uncovered in
each facet. Duplicating a matching attaining $q$, then adding the
rungs at all its unmatched sites in $T$, attains that lower bound.
König's theorem proves the identity.

In a square-free graph, $T$ is independent in $K$, so $C$ meets
each edge of $K$ and $q\ge\nu(K)$. It follows that

$$
 0\le\alpha(J_{e_i}(A))-N\le |C|-\nu(K)=\alpha(K)-|T|.
$$

The right side is exactly the improvement available with frozen facets.
An optimizer for this coordinate has a perfect matching in its unit-flip
intersection, in particular for every coordinate of a global optimizer.

## Other translations and sharp examples

For a nonzero even-weight translation $t$, quotient $J_t(A)$ by
the pairs $\{x,x+t\}$, retaining one edge when an orbit pair is
adjacent. The quotient is bipartite, since $t$ preserves parity. A
matching in the quotient lifts to twice as many disjoint edges. A
minimum vertex cover also lifts to a cover of twice its size. By König's
theorem the matching number of $J_t(A)$ equals twice that of the
quotient.

A three-coordinate translation already behaves differently on an exact
optimizer. In $Q_3$, remove the edges $(6,7),(0,4),(1,3)$.
The remaining nine edges contain no square and are optimal, since the
six square faces each permit at most three edges and each edge occurs
in two faces. Intersection with the translate by 7 consists of two
disjoint three-leaf stars centered at 2 and 5, with independence
number 6.

A weight-two translation can fail even when every coordinate is locally
optimal. Take the 22-edge $Q_4$ graph encoded by `0xd6bddb6d`;
bit positions enumerate edges in increasing order of direction and then
of the endpoint with that direction bit zero. For axes 0 through 3,
the following site matchings meet every missing crossing, with site
labels retaining their original zero bit in the split direction.

| Axis | Missing sites | Matching in the shared horizontal graph |
|---|---|---|
| 0 | 2, 8, 14 | (6,14), (0,2), (8,12) |
| 1 | 4, 9 | (4,12), (9,13) |
| 2 | 1, 10 | (0,1), (2,10) |
| 3 | 0, 3, 5 | (3,7), (4,5), (0,2) |

For translation 3 a cover of the intersection is
$\{1,2,4,7,12,15\}$. A matching of size six consists of
$(0,2),(1,3),(4,5),(6,7),(8,12),(11,15)$. Its independence number
is therefore 10. This example is two edges below the global maximum.

Both obstructions extend to every larger dimension. Take two copies of
the current graph and add rungs at the even vertices. This preserves
square-freeness. Certificates of coordinate optimality in old axes
duplicate in the two facets. The new axis is optimal because the old
graph has a perfect matching by the unit-flip theorem, and the chosen
crossing set has size half. For fixed odd $t$, the intersection has
no new rungs, doubling the matching deficiency
$2^{m-1}-\nu(J_t(A))$. For fixed even $t$ the new rungs occupy the
even vertices. If the old deficiency is $h$, at least $h$ old odd
vertices in each facet remain unmatched. Duplicating an old maximum
matching and joining its $h$ unmatched even vertices across facets
attains this lower bound. Thus the deficiency stays $h$. The
three-coordinate example has independence density $3/4$ in every
dimension, while the weight-two example has independence number
$2^{m-1}+2$.

Run `python unit_flip.py` to reproduce the accompanying integer checks.
The examples and finite checks test both mechanisms. The proof of the
tower theorem is the all-dimension argument above.
