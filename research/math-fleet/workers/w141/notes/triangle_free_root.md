# A triangle-free vertex forces order at least 21

Let $G$ be a finite simple four-regular graph with neither a four-cycle nor an eight-cycle. If some vertex $v$ belongs to no triangle, then $G$ has at least 21 vertices.

The four neighbors of $v$, called parents, are pairwise nonadjacent. Each parent has three neighbors other than $v$. These twelve vertices, called leaves, are distinct because two parents sharing a leaf would form a four-cycle with $v$. Group the leaves by their unique parent. Each leaf and each exterior vertex has at most one leaf neighbor in each group. Otherwise its two leaf neighbors in that group would form a four-cycle with their parent.

Let $L$ be the graph induced by the twelve leaves. Its maximum degree is three. A simple four-edge path in $L$ whose endpoints lie in different groups would give an eight-cycle when joined to $v$ through the endpoints' two parents.

## The leaf graph is a pseudoforest

Suppose a subgraph $F$ of $L$ has minimum degree at least two and contains a degree-three vertex $d$. Its three neighbors in $F$ induce a matching. A two-edge path on those neighbors would form a four-cycle with $d$. Choose an unmatched neighbor $c$. The vertex $c$ has a neighbor $b$ in $F$ other than $d$. The edge $bd$ is absent from $F$, by the choice of $c$. Take a neighbor $a$ of $b$ in $F$ other than $c$. It differs from $d$, and the edge $ad$ is absent from $F$, as it would close the four-cycle $a,b,c,d$. Each of the two neighbors of $d$ in $F$ other than $c$ now extends $a,b,c,d$ to a simple four-edge path. Those two possible endpoints lie in distinct groups. At least one belongs to a different group from $a$, producing an eight-cycle in $G$.

Thus every subgraph of $L$ of minimum degree at least two has maximum degree at most two. If a component had more edges than vertices, repeatedly deleting vertices of degree at most one would preserve the strict inequality. The remaining nonempty subgraph would have minimum degree at least two and average degree greater than two, a contradiction. Every component has at most as many edges as vertices, so $|E(L)|\le12$.

## Counting exterior vertices

Let $U$ consist of the vertices outside $v$, its four parents and its twelve leaves. Write $r=|U|=|V(G)|-17$ and $e_U=|E(G[U])|$. A vertex in $U$ can only be adjacent to leaves or to other vertices of $U$, since the parents and $v$ already have four neighbors. There are $4r-2e_U$ edges between $U$ and $L$. Each of the twelve leaves has three incident edges after its parent edge is omitted, giving

$$
|E(L)|=18-2r+e_U.
$$

For $r=0,1,2$ this is greater than twelve. It remains to exclude $r=3$. The bound on $|E(L)|$ then forces $e_U=0$ and $|E(L)|=12$. Every exterior vertex $q\in U$ has four leaf neighbors, one in each of the four groups.

If a leaf $a$ adjacent to $q$ starts a two-edge path $a,b,c$ in $L$, choose a neighbor $d$ of $q$ different from $a,b$ and outside $c$'s group. At most three of the four choices are excluded. Writing $p(x)$ for the parent of a leaf $x$, the eight vertices

$$
q,\ a,\ b,\ c,\ p(c),\ v,\ p(d),\ d
$$

form a simple cycle in that order. Consequently every neighbor in $L$ of a leaf of $L$-degree at least two must have no exterior neighbor. Such a neighbor has all three nonparent edges in $L$, hence has $L$-degree three.

Since $L$ has twelve edges on twelve vertices, it contains a vertex of degree at least two. All its neighbors have degree three. Applying the preceding property along paths in its component forces every vertex of that component to have degree three, including the starting vertex. This contradicts the bound on minimum-degree-two subgraphs. The only possibility is $r\ge4$, as claimed.

This gives a mathematical proof of the triangle-free-vertex subcase of the registered bounded Erdős 64 step. Separate checker receipts track the formal finite certificate for the entire canonical proposition.
