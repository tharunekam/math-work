# A direct exclusion of thirteen-vertex critical graphs

**Theorem.** A finite $K_4$-free graph on thirteen vertices and at most 28 edges cannot be vertex-critical for five colours. Here vertex-critical means that the graph has no proper four-colouring and every one-vertex deletion does. The statement about arbitrary graphs on at most thirteen vertices also requires exclusions at smaller orders.

## Extending a colouring on the high-degree vertices

Suppose such a graph $G$ exists. Every vertex has degree at least four, since a proper four-colouring after deleting a vertex of degree at most three extends to it. Write $H$ for the induced graph on vertices of degree at least five and $L$ for the induced graph on vertices of degree four. In a proper four-colouring of $H$, the available list at a vertex $u$ of $L$ excludes colours seen on its neighbours in $H$. Its size is at least $\deg_L(u)$.

We use two elementary list-colouring observations on a connected graph $C$ whose lists have size at least the corresponding degrees. If some list has size strictly larger than its degree, root a spanning tree there and greedily colour in decreasing order of depth. Every other vertex has an uncoloured parent. If $u,v$ are adjacent, $C-u$ is connected, and the list at $u$ contains a colour outside the list at $v$, assign this colour to $u$. Root a spanning tree of $C-u$ at $v$ and apply the same greedy order. At the last step the edge to $u$ excludes no colour from $v$'s list.

## The low-degree graph is a forest of odd cycles and bridges

Suppose $L$ contains an even cycle and choose a shortest one, of length $k$. Every chord joins same-parity positions, since an opposite-parity chord gives a shorter even cycle. Two chords sharing one endpoint, together with the arc between their other endpoints avoiding the shared endpoint, give a shorter even cycle. Two disjoint noncrossing chords can replace their two disjoint even arcs, again shortening the cycle by a positive even number. For crossing chords with cyclic endpoints $a,b,c,d$ and chords $ac,bd$, combining both chords with the arcs $ab,cd$, or with the arcs $bc,da$, gives two even cycles whose lengths sum to $k+4$. For $k>4$ at least one is shorter. For $k=4$ both chords give $K_4$. The chosen cycle therefore induces a graph with at most one chord.

Vertex-criticality four-colours the complement of this nonempty vertex set. Its remaining lists on the cycle have size at least the degrees in the induced cycle graph. If two adjacent lists differ, choose the direction admitting a colour difference and apply the second greedy observation, since deleting any cycle vertex leaves a connected graph. If all lists agree, alternate two colours around the even cycle. When there is a chord, its endpoint has a list of size at least three; colour that endpoint with a third colour. This extends to a four-colouring of $G$, a contradiction.

Consequently every block of $L$ is a bridge or an odd cycle, aside from isolated vertices. Indeed, a two-connected block containing a cycle and another edge contains three internally disjoint paths with common endpoints. A chord or a path outside the cycle with two distinct attachments supplies the third path. Two of these paths have lengths of the same parity and form an even cycle. In a component made of these blocks, adjoining a bridge adds one vertex and one edge, and adjoining a cycle of length $s\ge 3$ adds $s-1$ vertices and $s$ edges. In particular, with $l$ vertices and $c$ components,
$$
2|E(L)|\le  3(l-c).
$$

## Counting high vertices

Let $h=|H|$, $e=|E(H)|$, and $D=2|E(G)|-52\le 4$. All excess above degree four occurs on $H$, so $h\le  D$. Counting the incidences in $L$ and $H$ gives
$$
2|E(L)|=52-8h-D+2e,\qquad 13+3c+2e\le 5h+D.
$$
There is at least one low vertex. The inequalities force $3\le  h\le 4$.

Call two nonadjacent high vertices a *useful pair for a component* if both are neighbours of a vertex in that component. Identifying their colours gives that vertex a list larger than its low degree. A single such identification, keeping the other high colours distinct, is a proper high colouring because $h\le 4$.

If a component has no useful pair, every low vertex in it has a clique of high neighbours. It has at most two such neighbours by $K_4$-freeness, and hence has low degree at least two. A leaf block is then an odd cycle, with two adjacent non-cutvertices of degree two. For a component consisting of one cycle, take any adjacent pair. Each of these vertices has two adjacent high neighbours, and the two high edges are distinct, since identical edges would give $K_4$ with the low edge. If a high colouring sends these two edges to distinct unordered pairs of colours, the two low lists have size two and differ. The second greedy observation colours the component.

In particular $L$ cannot be connected. A useful pair suffices when it exists, and otherwise distinct high colours work. If $H$ is independent, giving all its vertices the same colour works simultaneously for every low component. Each component has a low-degree-at-most-two vertex by the block count, hence has a vertex with at least two high neighbours and a list surplus. If $h=3$ and $c\ge 2$, the counting inequality forces $e=0$. We are left with $h=D=4$, every high vertex having degree five, and three possible parameter combinations.
$$
(e,c)=(1,2), (1,3), (2,2).
$$

## Two components

For any low component $C$ containing a vertex with at least three high neighbours $K$, consider a useful pair $f$ for the other component. First identify $f$ in $H$. Either two members of $K$ already coincide or the image of $K$ has at least three vertices. The quotient has at most two edges, so in the latter case it contains a nonadjacent pair in the image of $K$. Identify that pair as well and give the resulting vertices distinct colours. Both components now have a surplus.

Suppose the other component has no useful pair. Its two distinct high edges described above force $e=2$. A single useful identification from $C$ works for both components whenever the images of these two edges stay distinct. This is always true for two disjoint high edges. For adjacent high edges, the only exceptional identification joins the two leaves of their path. If every useful pair for $C$ is this exceptional one, the fourth high vertex $d$ is isolated in $H$ and has no low neighbour shared with any other high vertex in either component. Its five low neighbours must all have low degree three. For $e=2,c=2$, the low graph has nine vertices and ten edges, hence three cycles. Each cycle consumes at least two vertices beyond one root per component. There is space for just three triangles and one bridge. Only the two bridge endpoints can have odd degree. This contradicts the five low neighbours of $d$.

It remains to treat two components in which no low vertex has three high neighbours. Then every low vertex has low degree at least two. If $e=1$, $L$ has nine edges, and all its nine vertices have degree two. The two components would be odd cycles with total order nine, impossible since the sum of two odd lengths is even. If $e=2$, the three triangles and one bridge described above have total low-degree excess two above the minimum of two. The bridge endpoints each have odd degree at least three. Thus every other low vertex has degree two, and the three triangles are disjoint. The bridge joins two of them, leaving a standalone triangle.

That triangle extends any proper high colouring with at most one pair identified. Each of its vertices has two high neighbours. If a list has a surplus, extension follows at once. Otherwise its three lists have size two. Unless they are all equal the second greedy observation works. Equality would give a common unordered pair of forbidden colours. At least one of those is used by a unique high vertex, since at most one colour class has been identified. This high vertex neighbours all three triangle vertices, a $K_4$. For the other component choose a single useful identification if possible and distinct high colours otherwise. The triangle extends either choice.

## Three components

Here $e=1$, $L$ has nine edges, and its cycle rank is three. It consists of three triangles joined at cutvertices, distributed over three components, allowing isolated vertices. There are no bridges because the three triangles use all six vertices beyond the three roots.

If no component is isolated, each is a standalone triangle. Colour $H$ with two colours, assigning one endpoint of its unique edge a private colour and all others the second colour. Failure of the greedy test on any triangle would require all three low vertices to see both high colours, making them all adjacent to the private-colour vertex. This is a $K_4$.

An isolated low vertex neighbours all four high vertices, so it extends every noninjective high colouring. At most two nonisolated components remain, and each has a useful pair since their absence would require two distinct edges of $H$. If there is just one nonisolated component, use any such identification. If there are two, use one useful pair from each whenever their identifications are compatible. Only the unique high edge $ab$ can obstruct those two identifications. For any fixed nonedge, the only possible incompatible nonedge joins its common endpoint to the other end of $ab$. Therefore mutual incompatibility of every choice forces the two useful-pair families to be exactly $\{at\}$ and $\{bt\}$ for one isolate $t$. The remaining high isolate $d$ cannot share a low neighbour with another high vertex in a nonisolated component. Any low neighbour there would have low degree three, which is impossible in a graph built only from triangles. The isolated low vertices alone cannot provide its five neighbours. This exhausts all parameter combinations. $\square$

## Independent finite check

The final three parameter combinations generate 57 low-forest shapes. Accounting for the two possible two-edge high graphs gives 64 shape pairs. Assigning every low vertex exactly $4-\deg_L(v)$ high neighbours, requiring each high vertex to have total degree five, and rejecting four-cliques leaves 822,763 assignments across those fixed representatives. Different assignments can represent isomorphic graphs. All 822,763 pass the two greedy extension tests. A second search then constructs an explicit four-colouring for each assignment using the selected high colours and checks it on every high, low and crossing edge.

The [forest generator](cactus_forest_shapes.py) attaches a new bridge or an odd cycle at a single vertex. Its rooted block descriptions sort the branches at each cutvertex and compare the two orientations at each cycle. It takes the minimum over all vertex roots in each component and sorts components. The [colouring checker](cactus_colour_check.cpp) tries every high-neighbour subset permitted by the degree of each low vertex. To reproduce both stages with Python 3 and a C++20 compiler, run `python3 cactus_forest_shapes.py`.
