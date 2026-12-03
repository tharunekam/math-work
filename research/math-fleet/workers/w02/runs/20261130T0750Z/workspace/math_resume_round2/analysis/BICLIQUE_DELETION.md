# Sets whose deletion costs at most one colour in triangle-free graphs

Let \(B\) be a finite nonempty triangle-free graph. The following are equivalent.

1. For every finite triangle-free graph \(G\) of chromatic number at least three containing an induced copy of \(B\), one has \(\chi(G-V(B))\ge\chi(G)-1\).
2. The graph \(B\) is independent or complete bipartite.

For an independent \(B\), give its vertices one fresh colour. For a complete bipartite \(B\) with both sides nonempty, let \(q=\chi(G)\ge3\), and suppose the remainder has a colouring with at most \(q-2\) colours. Regard it as a colouring from a palette of exactly \(q-2\) colours, allowing empty classes. Keep \(q-3\) colours and erase the remaining class \(I\). Give the two sides of \(B\) two fresh colours. Each member of \(I\) can see at most one side, since every cross-pair of vertices of \(B\) is an edge and \(G\) is triangle-free. Recolour each member of the independent set \(I\) with a free one of the two colours. This gives a \((q-1)\)-colouring of \(G\), a contradiction.

For the converse, if \(\chi(B)\ge3\), take \(G=B\) together with an isolated vertex. Deleting \(B\) leaves chromatic number one. Now let \(B\) be bipartite with an edge, and suppose it is connected and incomplete as a bipartite graph. Choose nonadjacent vertices \(u,v\) in opposite sides. Their distance in \(B\) is odd and at least three. Add one vertex adjacent to just \(u,v\). This gives a triangle-free three-chromatic graph, since closing a shortest \(u,v\) path through the new vertex gives an odd cycle, and a third colour suffices for the added vertex. Removing \(B\) leaves a single vertex. Finally let \(B\) have two or more components and contain an edge \(uv\). Choose \(z\) in another component. Add two independent vertices \(x,y\) with original neighbours \(\{u,z\}\) and \(\{v,z\}\), respectively. Both neighbourhoods are independent, and \(u,x,z,y,v,u\) is a five-cycle. Thus the full graph is triangle-free and three-chromatic while the remainder is independent. This proves the equivalence.

Each counterexample persists at every sufficiently large prescribed ambient chromatic number. Retain \(B\) as an induced set of original vertices inside the Mycielski graph \(M(G)\). The old remainder is nonempty in each example above. Give all clones one fresh colour and give the apex any colour used on the old remainder. This proves \(\chi(M(G)-V(B))\le\chi(G-V(B))+1\), whereas \(\chi(M(G))=\chi(G)+1\). The deletion loss stays at least two. Iteration realizes every integer chromatic number at or above the starting example.

## Consequences for minimum witnesses

Write \(h(q)\) for the least order of a triangle-free \(q\)-chromatic graph. If \(H\) attains \(h(q)\) and \(q\ge3\), deleting any nonempty induced independent set or complete bipartite subgraph gives chromatic number exactly \(q-1\). Minimality gives the upper bound and the theorem gives the lower bound. In particular

\[
 h(q)-h(q-1)\ge\max\{|V(B)|:H[V(B)]\text{ is independent or complete bipartite}\}.
\]

Deleting any two distinct vertices of \(H\) also leaves chromatic number \(q-1\). Thus for every \(w\) the graph \(H-w\) remains \((q-1)\)-chromatic under deletion of any one further vertex. The classification above concerns guarantees over all triangle-free supergraphs. Its counterexamples include ambient graphs of arbitrarily high chromatic number. Their orders are unrestricted.

## Sampling independent sets and bicliques together

Let \(G\) be any finite triangle-free \(q\)-chromatic graph with \(q\ge3\), and let \(\mu\) be a probability distribution on vertex sets inducing independent or complete bipartite graphs. Set \(p_v=\Pr_{B\sim\mu}(v\in B)\). For \(1\le t\le q-2\),

\[
 h(q-t)\le \sum_{v\in V(G)}(1-p_v)^t.
\]

After each deletion, restricting the next sampled set to the surviving vertices leaves an empty set, an independent set, or a complete bipartite graph. Until \(t\) deletions have been made, the current graph has chromatic number at least three immediately before each deletion. Induction by the theorem gives a final chromatic number of at least \(q-t\), and vertex truncation gives order at least \(h(q-t)\). Take expectations over \(t\) independent samples. For the uniform distribution on closed stars indexed by their centres, this gives \(h(q-t)\le\sum_v(1-(d_G(v)+1)/|V(G)|)^t\). For open neighbourhoods alone the same argument works up to \(t=q-1\), since deleting an independent set always costs at most one colour.

These are ordinary graph-theoretic statements. They give a lower bound on the adjacent order difference and additional restrictions on possible witnesses for the upper-ratio question.
