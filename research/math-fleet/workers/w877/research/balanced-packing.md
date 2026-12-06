# An exact packing ratio still contains the full Ramsey order problem

For a finite graph, write $n$ for the order, $a$ for the independence number and $b$ for the maximum number of vertex-disjoint pentagons with no edges between different members of the family. Fix any rational number $r>2$. A bound $n\le C a^s$ for every triangle-free, four-cycle-free graph of independence number at least one is equivalent, up to its constant, to the same exponent bound for **2-connected** such graphs satisfying $a=rb$. One may additionally impose $\Delta\le\varepsilon a$ for any prescribed constant $\varepsilon>0$. Here 2-connected means that deleting any one vertex leaves the graph connected.

The statement applies to an order bound with any real $s>0$. It preserves the exponent by adding only a constant multiple of $a$ vertices. The exponent with $s<2$ remains open. The triangle-free order problem suffices for the full Erdős 159 statement through the registered R2 reduction and the degree rescaling. [R2 and the degree rescaling](degree-rescaling.md)

## A concrete choice at ratio four

Every nonempty triangle-free, four-cycle-free $G$ is an induced subgraph of a 2-connected graph $H$ of the same class with

$$b(H)=3a,\qquad \alpha(H)=12a,\qquad |H|=n+25a-b,\qquad
\Delta(H)\le\max\{4,\Delta(G)+1\}.$$

In particular $\Delta(H)\le\alpha(H)/3$. Thus a power saving established solely at $\alpha(H)=4b(H)$ implies that same exponent saving for all the input graphs. The same formulas, including the degree fraction, hold for four-cycle-free graphs that may contain triangles.

## Constructing the graph for an arbitrary rational ratio

Choose a positive integer $p$ divisible by the denominator of $r$ with $(r-2)p\ge6$. It may be increased to accommodate the required degree fraction. Set

$$k=pa-b,\qquad m=((r-2)p-1)a+2b.$$

The original graph has $b\le a/2$, because two independent vertices can be chosen from each of its mutually anticomplete pentagons. Here four-cycle exclusion rules out chords on a five-cycle. We have $m\ge5a\ge5$ and $k\ge0$. Use a cycle of length $2m$ as the backbone. Mark its even and odd positions separately in cyclic order.

For every connected component $C$ of $G$ of order at least two, take a depth-first spanning tree. Its rooted leaves are independent. Indeed an edge between two different depth-first subtrees cannot occur in an undirected graph, since exploring the first endpoint would discover the other endpoint before returning. The unrooted tree leaves therefore number at most $\alpha(C)+1$, accounting for the root if it has tree degree one. Use each unrooted leaf once as an attachment vertex. For an isolated vertex, use that vertex twice. There are at most $2a$ attachments in total, since the independence numbers of components sum to $a$ and each nonempty component contributes at least one to this sum.

Join these attachments, by one edge apiece, to distinct even positions of the backbone, with at least four backbone edges between successive chosen positions in cyclic order. This is possible by using every other even position for the first $M$ attachments, where $2M\le4a\le m$. In particular a singleton attaches at two different positions. Distinct components use distinct positions.

Add $k$ fresh pentagons indexed from $0$ to $k-1$. On pentagon $j$, join two different vertices respectively to the odd backbone positions indexed $j$ and $j+2$ modulo $m$. Those two positions have distance four on the backbone since $m\ge5$. Each odd position receives at most $2\lceil k/m\rceil$ attachment edges. Each original nonsingleton vertex receives at most one edge, a singleton receives two, and a fresh pentagon vertex has degree at most three. Thus

$$\Delta(H)\le\max\{\Delta(G)+1,\;3,\;2+2\lceil k/m\rceil\}.$$

## Connectivity and short cycles

Removing a backbone vertex leaves a path and at least one remaining attachment for each original component and each new pentagon. Removing a vertex from a fresh pentagon leaves a path with at least one remaining attachment. Removing an isolated input vertex removes only its piece. For any removed vertex $v$ in a nonsingleton original component, each component of its spanning tree minus $v$ contains an original unrooted leaf different from $v$. A vertex at greatest tree distance from $v$ in that component is such a leaf. Its attachment survives. This proves 2-connectivity.

Consider a simple cycle meeting the backbone and leaving it. Each excursion into a piece uses two attachment edges. An excursion has length at least three except through an original singleton, where it has length two. With just one excursion, its two backbone endpoints are at distance at least four. With at least three excursions, their lengths already sum to six. With exactly two, the lengths sum to at least six if neither traverses a singleton. If one traverses a singleton, its two even backbone endpoints each have only one attachment edge. The cycle must therefore use a backbone edge at both endpoints. They are distinct edges, since the endpoints are at distance at least four. This again gives length at least six. The backbone itself has length at least ten. All triangles, four-cycles, and pentagons are consequently internal to original components or fresh pentagons.

## Independence number and packing number

An independent set uses at most $a$ vertices of $G$, at most $m$ from the backbone, and at most two from each fresh pentagon. To attain all three bounds, choose a maximum independent set in $G$ and all odd backbone vertices. The original attachments go to even vertices. On each fresh pentagon the two attachment vertices may be forbidden, but the three remaining vertices include an independent pair. Thus $\alpha(H)=a+m+2k=rpa$. All pentagons were classified above, and every new one is anticomplete to $G$ and to the other fresh pentagons. Hence $b(H)=b+k=pa$. Counting vertices gives $|H|=n+[(2r+1)p-2]a-b$.

For $r=4$ and $p=3$, $m=5a+2b$, $k=3a-b\le m$, giving the stated concrete formulas. More generally $m\ge(r-2)pa/2$, so $k/m\le2/(r-2)$. In any four-cycle-free graph each vertex neighborhood induces a matching plus isolated vertices. A path of two edges in the neighborhood would close a four-cycle through its center. Hence $\Delta(G)\le2a$ and $\Delta(G)+1\le3a$. In particular the degree-fraction restriction also holds for inputs that contain triangles. Put $C_r=\max\{3,2+2\lceil2/(r-2)\rceil\}$. Then $\Delta(H)\le C_r a$. Choosing $p$ also to satisfy $rp\varepsilon\ge C_r$ gives $\Delta(H)\le\varepsilon\alpha(H)$.

If the restricted class satisfies $|H|\le C\alpha(H)^s$, then $n\le |H|\le C(rp)^s a^s$ for every nonempty input. Restriction gives the reverse implication. At the endpoint $r=2$, the deficit is zero and the graph consists exactly of its packed pentagons. [Zero and fixed deficits](fixed-deficit.md)

The finite replay checks 65 labeled inputs of orders one through four and nine additional cases. It computes the independence number of each output from its adjacency, enumerates its short cycles, and checks connectivity after every single-vertex deletion. [Replay program](balanced_replay.py) · [Replay output](balanced-replay.txt)
