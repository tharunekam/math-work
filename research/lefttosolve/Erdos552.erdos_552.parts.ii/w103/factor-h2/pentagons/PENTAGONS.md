# Five-cycles at every edge in the missing-order bands

Let G be a simple quadrilateral-free k-regular graph on N vertices. Write M for the number of five-cycles containing a specified edge uv. Count each cycle once, in the orientation u–a–x–b–v–u. The following bound permits triangles.

    2(k−1)² ≤ N + max(k−2,0) + M.

Take all endpoints x of length-two paths u–a–x with a different from v and x different from u. There are exactly (k−1)² such endpoints. For given u and x, the intermediate vertex is unique since two common neighbors yield a quadrilateral. The same count holds for v. Their endpoint sets therefore intersect in at least 2(k−1)²−N places. Each common endpoint gives a five-cycle unless a=b. In that event a is the unique common neighbor of u and v, and x is one of its k−2 neighbors other than u and v. The opposite vertex x uniquely determines both intermediate vertices. Conversely, a fixed distinct pair a,b admits at most one opposite vertex x. The bound and these uniqueness statements are kernel checked in EdgePentagons.lean.

## Consequence at the target orders

Write m=k−1 and s=c+4. In the target band N<(k+c+3)²=(m+s)². When s²≤m, the checked inequality gives m²≤M+(2s+2)m. Consider the simple bipartite graph whose left vertices are the m choices for a and whose right vertices are the m choices for b. Join a pair precisely when it extends to a five-cycle. At most (2c+10)m of the m² potential edges are missing.

Label each of the two sets of choices by the residues modulo m. The m matchings b=a+t partition all pairs, so one matching contains at least m−2c−10 realized edges. Their opposite vertices are distinct and lie outside both endpoint neighborhoods. The two sets of intermediate neighbors can share only the unique common neighbor of u and v. If this vertex occurs in two paths, discarding either one leaves at least k−2c−12 internally vertex-disjoint length-four paths between u and v, in addition to the edge itself. The cyclic matching and last deletion are paper arguments. The edgewise density estimate and the uniqueness and nonadjacency statements it uses have passed Lean.

## Exact counting identity

Let D(w) consist of the other vertices sharing no neighbor with w. Write r=N−1−k(k−1), t(w)=|D(w)∩Γ(w)|, and let τ be the number of common neighbors of u and v. Every D(w) has size r and τ belongs to {0,1}. The complement of the two-path endpoint set from u is the disjoint union D(u)∪Γ(v). Expand its intersection with the corresponding complement from v. The four terms are |D(u)∩D(v)|, t(u), t(v), and τ. For k≥2, exactly (k−2)τ common endpoints arise from paths with the same intermediate neighbor. Consequently

    M = k²−3k+1−r + |D(u)∩D(v)| + t(u)+t(v) − (k−3)τ.

The Python checker compares this formula with direct enumeration of simple paths around each edge. The tests cover every labeled regular quadrilateral-free graph on one to six vertices and five larger examples, including a graph with triangles. This supplies a necessary structural condition throughout the missing-order bands. Excluding all graphs at some order in arbitrarily large bands remains open.
