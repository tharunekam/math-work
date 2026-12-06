# Affine incidence on a pentagon packing

Let $F$ be a finite field of order $q$, and fix $X\subseteq F$ of size $2\le h\le q$. For every affine function $L(t)=ut+v$ on $F$, take a pentagon with vertices $(L,i)$ indexed cyclically by $i\in\mathbb Z/5\mathbb Z$. The $q^2$ pentagons are mutually anticomplete. Add an independent set of vertices $(i,x,y)$ for $x\in X$, $y\in F$. Join $(L,i)$ to $(i,x,y)$ exactly when $L(x)=y$.

The resulting graph has $5q^2+5hq$ vertices. Each pentagon vertex has degree $h+2$, and each outside vertex has degree $q$. The graph is 2-connected, has girth five, and has exactly its $q^2$ marked pentagons as five-cycles. Its independence number is $2q^2+3hq$. It has exactly five maximum independent sets for $h<q$ and eleven for $h=q$.

## Short cycles and connectivity

Passing through an outside vertex on a simple cycle moves from one affine function to a different function at the same position $i$ and costs two edges. Traversing a pentagon edge preserves the function and changes $i$ by one. A cycle using any outside vertex needs at least two such passages to return to its starting function. In length four it would have exactly two passages and no pentagon edge, requiring two distinct functions to coincide at two different abscissas. Indeed, two distinct common outside vertices at the same position must have different abscissas. In length five, two passages would leave precisely one pentagon edge, which cannot return the position index to its starting value. Three passages cost at least six edges. The only remaining short cycles stay inside their original pentagon.

Fix a position $i$ and two abscissas $x_0,x_1\in X$. Each ordered pair $(y_0,y_1)$ is realized by a unique affine function with $L(x_j)=y_j$. The subgraph on this position's pentagon vertices and the outside vertices at those two abscissas is therefore $K_{q,q}$ with every edge subdivided once. Deleting a subdivision vertex removes one edge from the underlying complete bipartite graph, leaving it connected. Deleting an original vertex leaves a connected subdivided copy of $K_{q-1,q}$ or $K_{q,q-1}$ with pendant subdivision vertices. Here $q\ge 2$. Restoring the other outside vertices preserves connectivity after any single deletion since each has $q$ distinct neighbors in the subdivided graph. Finally, $q^2$ pairwise vertex-disjoint edges join every two consecutive position layers. All five layers therefore remain connected to each other after any single vertex deletion.

## Independence number and all equality cases

For an independent set $I$, let $Y$ be its outside vertices. Say that position $i$ on $L$ is touched if $(L,i)$ has a neighbor in $Y$. Let $s_L$ count the touched positions and let $2-d_L$ be the independence number of the graph induced by the untouched positions of this pentagon. Then $0\le d_L\le2$ and $s_L\le3+d_L$, since the $5-s_L$ untouched positions include $2-d_L$ independent vertices. Count incidences between $Y$ and touched pentagon vertices. Each element of $Y$ lies on $q$ functions and every touched position receives at most $h$ incidences. Hence
$$
q|Y|\le h\sum_Ls_L\le 3hq^2+h\sum_Ld_L.
$$
Combining this with $|I|\le |Y|+2q^2-\sum_Ld_L$ gives
$$
|I|\le 2q^2+3hq-(1-h/q)\sum_Ld_L.
$$
For equality in the maximum, fix two nonadjacent position indices, choose those two vertices on every pentagon, and include all outside vertices at the other three position indices. This gives $2q^2+3hq$ vertices.

Every maximizing set makes both incidence inequalities tight. In each position layer, any pentagon vertex adjacent to a chosen outside vertex must therefore have all $h$ outside neighbors chosen. Connectivity of the position layer shows that the outside vertices in it are either all chosen or all omitted. Also, each individual inequality $s_L\le3+d_L$ is tight, so every untouched vertex is selected and these vertices form an independent set. Consequently every maximizer has a common independent set $J$ of untouched indices, selects precisely the indices of $J$ on every pentagon, and selects all outside vertices at indices outside $J$. When $h<q$, the upper bound forces $\sum_Ld_L=0$ and $|J|=2$, giving the five nonadjacent pairs. When $h=q$, every independent $J$ gives $|J|q^2+(5-|J|)hq=5q^2$. The empty set, five singletons, and five nonadjacent pairs give eleven maximizers.

The maximum anticomplete packing is $b=q^2$, the deficit $\alpha-2b$ is $3hq$, and the number of outside vertices is $5hq$. [Finite replay](affine_replay.py) · [Results](affine-replay.txt)
