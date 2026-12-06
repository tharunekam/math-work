# Degree quotas and distances between marked vertices

Let $H$ be a spanning subgraph of $G$ that meets the prescribed lower degree quota at every vertex. Whenever a vertex meets its quota exactly in $G$, all its incident edges survive in $H$. In each of the original distance-two, distance-three, and distance-four cases, the marked endpoints have degree two and every neighbor of either endpoint has degree three. Every edge of a shortest walk of length at most four touches an endpoint or one of its neighbors. The same walk therefore survives in $H$, and taking a subgraph cannot shorten its distance.

Apply the previously kernel-verified independent-high-vertices theorem with quota two at the marks and three elsewhere. The resulting graph has independent vertices of degree at least four and keeps the original marked distance for these three cases. Reachability of the marked endpoints suffices for the geodesic argument in the finite search. Other components may remain. This argument preserves the public hypotheses in the original two-reduction packet.

Distance five is sharp for this statement. On vertices 0 through 9 take the edges
`(2,3) (1,5) (3,5) (4,5) (1,6) (3,6) (4,6) (0,7) (2,7) (2,8) (3,8) (4,8) (0,9) (2,9) (7,9)`.
Mark 0 and 1. Both have degree two, all four of their neighbors have degree three, and vertices 2 and 3 have degree four. Deleting the edge between 2 and 3 preserves all quotas. The breadth-first layers from 0 before deletion are `{0}, {7,9}, {2}, {3,8}, {4,5,6}, {1}`. After deletion they are `{0}, {7,9}, {2}, {8}, {3,4}, {5,6}, {1}`.

The deterministic replay in `search/short_quota_distance.mjs` tested 15,943 connected simple graphs with the declared degrees and a removable edge. It found 4,141 tests at distance two, 4,395 at distance three, and 4,787 at distance four. The distance was preserved in all 13,323 tests. Of 2,198 tests at distance five, 108 changed the distance.

`edge-minimal/ShortQuota.lean` contains the general proof and its independent-high-vertices corollary. Their formal checker receipt is pending. The numerical replay and sharper statement can be used independently of the ongoing stock checks on the existing public submission files.
