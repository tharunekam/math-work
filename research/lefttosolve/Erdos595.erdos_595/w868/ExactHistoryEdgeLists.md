# An exactly precoloured triangle-free graph can prescribe arbitrary lists on its uncoloured exterior

Let $B$ be a simple graph. For each edge $e$ choose any set $F_e\subseteq\mathbb N$ of forbidden colours. There is a graph $H$ containing $B$ as an induced subgraph. Its complementary induced subgraph $W$ is triangle-free and comes with one specified edge colouring $d:E(W)\to\mathbb N$. For **every** $b:E(B)\to\mathbb N$, the two prescribed colourings extend simultaneously to a triangle-avoiding colouring of $H$ precisely when $b$ has no monochromatic triangle and $b(e)\notin F_e$ for every edge. The colours in both prescriptions retain their values.

The construction preserves $K_4$-freeness in both directions. Without the precolouring, $H$ admits a countable triangle-free edge cover exactly when $B$ does. Taking $B=K_2$ and forbidding every natural number on its edge gives a two-vertex obstruction to inferring joint extendibility from the individual end-neighbourhoods.

## The fixed rim and its independent guards

Use a triangle-free graph $T$ with a symmetric edge labelling $q:E(T)\to\mathbb N$ such that every $f:V(T)\to\mathbb N$ has an edge $xy$ satisfying $f(x)=q(xy)=f(y)$. The elementary continuum-sized example from [ContinuumFixedRim.md](ContinuumFixedRim.md) suffices. The sharper example in [FixedLabelUnrestrictedRim.md](FixedLabelUnrestrictedRim.md) has cardinality $\aleph_1$. A vertex assignment avoiding all these equalities is called an adapted colouring. This terminology is due to [Hell and Zhu](https://doi.org/10.1016/j.ejc.2007.11.015).

Fix a regular uncountable cardinal $\kappa\geq |V(T)|$ and an independent set $A$ of size $\kappa$. We construct a triangle-free labelled graph with the following two properties for each prescribed $n\in\mathbb N$.

1. It has an adapted colouring equal to $n$ on all of $A$.
2. In every adapted colouring, fewer than $\kappa$ vertices of $A$ have colour different from $n$.

For every $j\ne n$ and $S\in[A]^\kappa$, take a separate copy $T_{j,S}$ of $T$. On its internal edges use the composite of $q$ with a bijection $\pi_j:\mathbb N\to\mathbb N\setminus\{j\}$. Choose an injection from its vertex set into $S$, and join each vertex to its image by one edge of label $j$. These are all the edges. Each private copy is triangle-free. An edge of its matching lies in no triangle since the guards are independent, no private vertex has a second guard neighbour, and a guard meets at most one vertex of this particular copy.

The assignment $n$ on the guards and $j$ on the vertices of $T_{j,S}$ is adapted. Now suppose that an adapted assignment takes the value $j\ne n$ at $\kappa$ guards. Use those guards as $S$. Every private vertex of $T_{j,S}$ must avoid $j$, or its matching edge violates adaptation. Applying $\pi_j^{-1}$ to the private assignment produces an adapted colouring of $(T,q)$, which is impossible. For each $j\ne n$ its guard class therefore has size less than $\kappa$. The union of countably many such classes still has size less than $\kappa$. In particular two adapted assignments to separate private systems on the same guards agree with $n$ at some common guard.

## Realizing the edge lists

Keep the given exterior vertices and edges of $B$. For each pair $(e,n)$ with $e=uv\in E(B)$ and $n\in F_e$, choose a new guard set $A_{e,n}$ of size $\kappa$. Attach two copies of the preceding labelled construction, one for $u$ and one for $v$, identifying just their corresponding guards. Different pairs use disjoint sets of old vertices. All these guards and private copies constitute $W$, and their specified edge labels constitute $d$. Join both $u$ and $v$ to all of $A_{e,n}$. Join $u$ to all vertices in its own private copies for this pair, and do the same for $v$. Add no other edges.

Suppose an extension exists. At $u$, the spoke colours from $u$ to this guard set and its private copies form an adapted assignment to the specified rim colouring. A failure of adaptation would give a monochromatic triangle with apex $u$. The same holds at $v$. Hence some $a\in A_{e,n}$ has both spokes of colour $n$. The triangle $uav$ forces $b(uv)\ne n$. Restriction also gives the triangle condition inside $B$.

Conversely take an admissible $b$ obeying the lists. For the pair $(e,n)$ colour the spokes from either endpoint to its guards by $n$, and all its spokes into its private copy indexed by $(j,S)$ by $j$. This is the adapted colouring just verified. A triangle with exactly one exterior vertex is therefore safe. A triangle with two exterior vertices must consist of the endpoints of some exterior edge $e$ and a single guard in $A_{e,n}$ for $n\in F_e$. Its two spokes have colour $n$ and its exterior edge has a different colour. The remaining triangles lie entirely in $B$ or $W$. This proves exact extension for arbitrary lists, including empty forbidden sets and empty allowed sets.

## Clique bounds and the two-vertex example

The old graph $W$ is triangle-free. Distinct private systems share only independent guards and have no edges between their private vertices. Every old vertex has at most two exterior neighbours, and the common old neighbours of any distinct exterior vertices form an independent set of guards. Consequently a four-clique meeting $W$ cannot contain one, two, three or four old vertices. Every four-clique of $H$ is already in $B$.

A countable triangle-free cover of $B$ extends to an unprescribed cover of $H$ by adding the old triangle-free subgraph $W$ and the bipartite graph of exterior-to-old edges as separate layers. Conversely any cover of $H$ restricts to $B$.

For $B=K_2$ with $F_e=\mathbb N$, the exact old colouring extends over either endpoint alone. The two canonical spoke assignments also extend it over both endpoints if their joining edge is omitted. With that edge present no colour is possible. The two ends have only independent common neighbours, and neither individual rim is unadaptable. In particular this failure of joint compatibility can occur on a $K_4$-free graph admitting three unprescribed triangle-free layers.

The result concerns a fixed colouring of the history. To use such edge lists in Erdős 595 one must obtain the required constraints under every countable triangle-avoiding colouring of a candidate host. The exact nonextendibility above and the countable cover obtained after forgetting the old labels verify the distinction in this construction. Related exact precolouring results for marked bipartite edge sets appear in [TracePaletteSaturation.md](TracePaletteSaturation.md).
