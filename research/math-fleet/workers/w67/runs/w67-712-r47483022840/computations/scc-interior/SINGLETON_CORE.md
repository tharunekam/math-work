# Singleton vertices on opposite sides

Call a vertex a marked singleton if it is marked active and has exactly one marked active predecessor on the opposite side. If A and B have \(u,v\) such vertices, then
\[
 uv\le u+v .
\]
There are \(uv\) directed edges between these sets and each of their endpoints receives at most one of them. If both sets have size at least two, they therefore each have exactly two vertices. On this \(2\times2\) subgraph all four indegrees are exactly one, so it is an alternating directed square.

The same argument applies to any two selected pairs of marked singleton vertices, one pair in each part. A stationary square cannot have all four vertex weights above \(1/2\). Indeed a selected face on it would have a same-side product greater than \(1/4\), contrary to the middle's marginal bound. Thus on at least one side there is at most one marked singleton of weight above \(1/2\). On that side SINGLETON_RESIDUAL.md also gives at most one unmarked singleton above \(1/2\). If there are two such heavy singletons altogether, one of them is unmarked, so one of the two weights is at most \(6/11\).

Consequently for at least one of the two parts, with \(k\ge2\) opposite marked rows, its total singleton deficiencies \(V\) are at least \((k-2)/2+5/11=k/2-6/11\). If there are zero or one heavy singleton, the bound \((k-1)/2\) suffices; if there are two, use the deficiency \(5/11\) on the smaller one. The inequality \(V\le2(k-\mathrm{part\ mass})\) yields the joint conclusion
\[
 A\le 3k_B/4+3/11\qquad\text{or}\qquad B\le3k_A/4+3/11.
\]
This is in addition to the separate bounds from ACTIVE_COUNT_CAPACITY.md. When a side has at most one marked singleton of any weight, at least \(k-2\) of its singleton weights are at most \(q=\max(3/7,\sqrt{3Z_\mathrm{side}/4})\), by the bound on unmarked pairs. Its deficiencies are therefore at least \((k-2)(1-q)+5/11\) if two exceptional weights are used; with at most one exceptional weight, use \((k-1)(1-q)\). These statements allow missing singleton labels with weight zero.

Run node verify_singleton_core.mjs. The replay enumerates labelled complete bipartite orientations through \(4\times4\), validates the two-sided indegree count and verifies the alternating-square conclusion directly. It also checks the stated two-tier numerical deficiency bound on rational weights.
