# A power saving from pairwise anticomplete pentagons

Let $G$ be a finite simple graph containing no four-cycle as a subgraph. Write $n=|V(G)|$, $a=\alpha(G)$, and let $b$ be the maximum size of a family of vertex-disjoint five-cycles with no edges between different cycles. Each five-cycle in a four-cycle-free graph is induced, since any chord would create a four-cycle. Thus $b\ge t$ exactly when $G$ contains an induced disjoint union of $t$ pentagons.

For $s\ge1$, put $F(s)=s(\lfloor\sqrt{2s-1}\rfloor+2)$, and put $F(0)=0$. Then

$$
\boxed{n\le 400b^2+4F(a).}
$$

In particular, forbidding an induced union of $t$ pentagons gives $n\le400(t-1)^2+4F(a)$. More generally, if $b\le K a^{1-\eta}$ for fixed $K>0$ and $0<\eta\le1$, then

$$
n=O_K\!\left(a^{2-\min(1/2,\,2\eta)}\right).
$$

The exponent is already $3/2$ when $b=O(a^{3/4})$. Triangles are allowed throughout.

## Proof

The empty graph satisfies the bound, so suppose $n\ge1$. Two distinct vertices have at most one common neighbor. Counting ordered two-edge paths by their middle vertex gives

$$
\sum_v d(v)(d(v)-1)\le n(n-1).
$$

By Cauchy–Schwarz the mean degree $d$ satisfies $d(d-1)\le n-1$, hence $d\le(1+\sqrt{4n-3})/2\le\sqrt n+1/2$. Let $H$ be induced by all vertices of degree at most $2\sqrt n+1$ in $G$. At least $n/2$ vertices survive, since otherwise the degree sum would exceed $n(\sqrt n+1/2)$. In particular, $\Delta(H)\le2\sqrt n+1$.

While the current induced graph contains a pentagon, record it and delete its five vertices together with all their current neighbors. Each pentagon vertex has two neighbors on the cycle, so a step removes at most $5+5(\Delta(H)-2)\le10\sqrt n$ vertices. All recorded pentagons are pairwise anticomplete in $G$, since $H$ and every subsequent graph are induced. There are at most $b$ steps.

The surviving induced graph $R$ has no pentagon and no four-cycle. Every independent set in $R$ has size at most $a$. The W41 bound `Erdos159Research.no_pentagon_induce_finset_order_bound` therefore gives $|R|\le F(a)$. Its hypotheses use absence as a subgraph, so cycles with additional ambient edges are covered. [Pinned Lean declaration](https://github.com/tharunekam/math-work/blob/161cb79e71fd63fb864c3c93bf0600bb1512dfc4/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/C4PentagonDeletion.lean#L14-L18)

Summing the sizes of the deleted sets gives $n/2\le |H|\le10b\sqrt n+F(a)$. The inequality $(\sqrt n/2-10b)^2\ge0$ implies $10b\sqrt n\le n/4+100b^2$. Substitution proves the boxed estimate.

## A complementary bound when the packing is small

Choosing a maximum family of $b$ anticomplete pentagons in the whole graph gives

$$
n\le 5b(2a-2b+1)+F(a-2b).
$$

After the closed neighborhoods of the first $j$ cycles have been deleted, an independent set of remaining vertices can be extended by two vertices from each of those $j$ cycles. The remaining graph has independence number at most $a-2j$. In a four-cycle-free graph the graph on the neighbors of a vertex has maximum degree at most one: a two-edge path among its neighbors would form a four-cycle through the vertex. Consequently at least half the neighbors can be chosen independently, and the remaining graph has maximum degree at most $2(a-2j)$. The next deletion removes at most $5(2(a-2j)-1)$ vertices. All selected cycles remain available until their turn. After the last deletion a further pentagon would contradict maximality. Applying the same W41 bound to the remainder and summing for $0\le j<b$ proves the formula.

## Relation to Erdős 159

For $n\ge8F(a)$, the boxed estimate forces $b\ge\sqrt{n/800}$. In particular a family with $a\to\infty$ and $n=a^{2-o(1)}$ contains induced unions of $a^{1-o(1)}$ pairwise anticomplete pentagons. This gives a necessary structure for a counterexample and an upper bound for classes where that structure is limited. A uniform bound on $b$ of the required sublinear order is false for arbitrary graphs: a disjoint union of $k$ pentagons has $b=k=a/2$. The unrestricted Ramsey exponent remains open.

W41's earlier theorem packs vertex-disjoint pentagons and deletes only their vertices. Its remainder has order at most $F(a)$, but those cycles can have edges between them. Here the packing parameter counts induced disjoint unions, and the proof charges closed neighborhoods after trimming high-degree vertices. [W41's vertex-disjoint packing theorem](https://github.com/tharunekam/math-work/blob/161cb79e71fd63fb864c3c93bf0600bb1512dfc4/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/C4PentagonPacking.lean#L77-L89)
