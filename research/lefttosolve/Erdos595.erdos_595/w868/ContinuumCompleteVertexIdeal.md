# Continuum-complete vertex ideal and stationary past-link obstruction

Written ZFC supporting result, 2026-12-09 UTC. This uses the exact countable triangle-free edge-cover notion (equivalently, an edge colouring by natural numbers with no monochromatic triangle). It is a consequence of elementary gluing and the earlier local-home conflict theorem, not a proof of the existence direction of Erdős 595. No Lean verification or independent review is claimed.

Write c = 2^aleph0. For a graph G, let I(G) consist of the vertex subsets A for which the induced graph G[A] is countably triangle-free-coverable.

## 1. The vertex ideal is closed under unions of at most c members

Let (A_i : i in I) be any family of members of I(G), with |I| <= c. On their union choose a single containing index p(v) for each vertex. Each fibre P_i = p^{-1}(i) is contained in A_i, hence coverable. Choose a countable avoiding edge colouring d_i of each fibre graph. Choose distinct binary sequences b_i in 2^N for the indices.

Colour an edge xy inside a fibre i by (0,d_i(xy)). Colour an edge joining two distinct fibres i,j by (1,n), where n is the first coordinate with b_i(n) != b_j(n). The palette is countable. A triangle wholly inside a fibre is split by d_i; one meeting exactly two fibres has one internal and two cross-fibre edges. A triangle meeting three distinct fibres cannot have all three first differences equal to n, since this would require three pairwise different binary bits at coordinate n. Thus the induced graph on the union is coverable.

This is a statement about induced VERTEX subsets, not arbitrary unions of coverable EDGE sets. In particular if G is not coverable, the collection of co-I(G) vertex subsets is closed under intersections of at most c members; every such intersection induces a noncoverable graph. Otherwise G would be the union of its complement (in the ideal by the theorem) and the intersection (in the ideal by assumption).

More generally a vertex map to at most c labels has some fibre inducing a noncoverable graph whenever G is noncoverable. This includes any simultaneous coding of countably many countable vertex colourings by a sequence of labels.

## 2. Simultaneous local-home conflict obstructions

Let G be noncoverable. For each j in an index family J with |J| <= c, take an arbitrary assignment of each edge of G to a home, requiring each home edge graph to be countably triangle-free-coverable. At vertex v let C_{j,v} be the graph on incident homes in which distinct homes conflict if they occur on the two spokes of some triangle centred at v. Define B_j = {v : chi(C_{j,v}) > aleph0}.

By LocalHomeConflicts.md, the graph induced by the complement of B_j is coverable. For completeness: on its edges choose home-internal avoiding colours d_h, choose proper countable local home colours q_v, and fix a vertex well-order. Colour xy (x<y) of home h by (q_x(h),q_y(h),d_h(xy)). In a monochromatic triangle x<y<z the first coordinates on xy,xz force their homes equal, and the second coordinates on xz,yz force their homes equal. The internal colour then splits the triangle. Restricting to the complement cannot add local conflicts.

By Section 1 the intersection B = intersection_{j in J} B_j induces a noncoverable graph. In particular, unlike combining independent edge splitters, here continuum many independent home systems can be handled at once. The conflict graphs in the definition of B_j refer to the original G: we do not assert their uncountable chromatic numbers survive restriction to B.

## 3. Ordered block version with one-sided past links

Let (P_i : i in I) be any partition of V into coverable induced blocks, indexed by a linearly ordered set I. For x in P_i let L^-_x be the induced graph on neighbours of x lying in blocks P_j with j<i. Let B = {x : chi(L^-_x)>aleph0}. Then G[B] is noncoverable exactly when G is noncoverable.

Indeed colour the graph induced by V minus B using separate palettes for same-block and cross-block edges. Same-block edges get the chosen avoiding colouring of their block. For a cross-block edge xy with x in the strictly later block, use q_x(y), where q_x is a proper countable vertex colouring of L^-_x. Any triangle of the good vertex set either lies in one block, has exactly two vertices in one block (and so two edge palettes), or has three distinct block indices. In the last case the vertex in the greatest block owns both its downward spokes, and the other two endpoints are adjacent in L^-_x. Their q_x colours differ. Thus V minus B lies in I(G). If G[B] were coverable then G would be coverable by Section 1; the reverse follows by restriction.

By Section 1, for every family of at most c such block partitions the intersection of their bad vertex sets still induces a noncoverable graph. This remains true after first restricting to any noncoverable edge subgraph, in particular a noncoverable colour class of any countable edge colouring of G, provided the blocks have coverable induced graphs there. The family can mix ordered-block and arbitrary home systems.

A sufficient condition for a vertex to be good is that its past link excludes K_{t,aleph1} for some positive finite t, by the Erdős–Hajnal closure argument already proved in RobustBipartiteLinkSupports.md. Consequently the bad vertices have K_{t,aleph1} in their past link for every finite t. This does not force all those supports to survive inside the common bad vertex set or share an edge.

## 4. Cardinal and stationary consequences

Suppose there exists a K4-free noncoverable graph and let kappa be the least cardinality of its vertex set. Every induced subgraph of size < kappa is coverable. Every set of at most c vertices induces a coverable graph by Section 1 applied to singletons. Hence kappa>c. If cf(kappa)<=c, partition the vertex set into cf(kappa) many pieces of size < kappa along a cofinal sequence of cardinals/ordinals; Section 1 would cover the whole graph. Thus cf(kappa)>c, without assuming that kappa is regular.

Set theta=cf(kappa), a regular uncountable cardinal. Take any continuous increasing exhaustive chain (A_alpha : alpha<theta) of subsets of V of size < kappa. Such chains exist by the definition of cofinality, allowing A_0 to be nonempty. Define
    S = {alpha<theta : some x outside A_alpha has chi(G[N(x) intersect A_alpha])>aleph0}.
Then S is stationary in theta. If it were nonstationary, take a closed unbounded C disjoint from S. Enumerate C increasingly and continuously as (gamma_i : i<theta). Use initial block A_{gamma_0} and the subsequent difference blocks A_{gamma_{i+1}} minus A_{gamma_i}, for i<theta. They partition V by continuity and exhaustiveness, and each is coverable by cardinal minimality. The earlier blocks of the difference indexed i have union A_{gamma_i}; by gamma_i outside S every vertex in that block has a countably colourable past link. The initial block has empty past link. Section 3 covers G, contradiction.

More precisely for ANY club C, not just one disjoint from S, the corresponding block system has a bad vertex set inducing a noncoverable graph of size kappa. This remains true simultaneously for at most c choices of filtrations and clubs. Given any countable colouring of the edges of a least witness, one colour graph is noncoverable, is K4-free and still has minimal cardinality kappa after deleting isolated vertices if desired. Apply the same result to that colour graph and the restricted filtrations. This produces a monochromatic noncoverable induced-in-the-colour-graph vertex set having all the specified past-link obstructions.

The stationarity is necessary, not sufficient. The bad cuts need not have bad witnesses at the first vertex of the corresponding block; the statement permits a later vertex outside the cut. Nor does stationarity alone imply a winning guessing strategy for arbitrary colour histories. The reduction does not claim that the least cardinal is regular, that I(G) is normal, or that a diagonal intersection of theta many co-ideal sets stays positive. Those stronger statements require additional arguments. No root construction, checker verdict or upstream submission follows from this note.
