# Four-regular graphs whose edges all lie in triangles

Let $G$ be a nonempty finite simple four-regular graph. Suppose every edge of $G$ lies in a triangle. If $G$ contains neither a four-cycle nor an eight-cycle, then $|V(G)| \ge 69$.

Two vertices have at most one common neighbor, since two distinct common neighbors would form a four-cycle with them. Thus each edge of $G$ lies in exactly one triangle. At a vertex $x$, the four incident edges are paired by their triangles, so exactly two distinct triangles contain $x$.

Form a graph $H$ with one vertex for each triangle of $G$. Each vertex $x$ of $G$ gives an edge between the two triangles through $x$. Two different triangles intersect in at most one vertex, since a common edge would lie in both. Thus $H$ is simple. Every triangle has three vertices, and at these vertices it meets three distinct other triangles. Hence $H$ is cubic. Two distinct vertices of $G$ are adjacent precisely when they lie in a common triangle, so $G$ is the line graph of $H$. Counting triangle-vertex incidences gives $3|V(H)|=2|V(G)|$.

Take a shortest cycle in $H$, of length $g$. It exists because each vertex of the finite graph $H$ has degree three. This cycle has no chord. At each cycle vertex the third incident edge therefore runs to a vertex outside the cycle. These third edges are distinct, even when they end at the same outside vertex. The $g$ cycle edges, in cyclic order, give a $g$-cycle in $G$. At any chosen cycle vertex we may insert its third edge between the two consecutive cycle edges in this list. Each neighboring pair in the resulting cyclic list still shares an endpoint in $H$, and no edge occurs twice. Choosing $s$ such insertions produces a cycle of length $g+s$ in $G$, for every $0\le s\le g$.

If $g=3$, one insertion gives a four-cycle. If $g=4$, the four cycle edges already give one. If $5\le g\le8$, take $s=8-g$ to produce an eight-cycle. Consequently $H$ has girth at least nine.

Starting from a fixed vertex of $H$, all nonbacktracking paths of length at most four are simple and have distinct endpoints. A repeated vertex on one path would give a cycle of length at most four. Two distinct simple paths to the same endpoint would give a cycle of length at most eight in their union. The numbers of paths of lengths zero through four are $1,3,6,12,24$, respectively. Hence $|V(H)|\ge46$, and the incidence count gives $|V(G)|\ge69$.

In particular, at every order from 13 through 20, a four-regular, square-free graph whose edges all lie in triangles contains an eight-cycle. The argument covers only the all-edges-in-triangles case of the registered Erdős 64 step. This file records a mathematical proof separately from the Lean checker receipts.
