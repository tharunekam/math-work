# A fixed path in the leaf incidence graph

Let e be the number of edges between the four excess points and four excess lines of a normalized 35-by-35 incidence geometry. Each exterior degree is three. Its edges to the opposite set of sixteen leaves therefore number 12−e on each side. Each tree leaf has two residual degrees of freedom. The graph on only the sixteen point-leaves and sixteen line-leaves consequently has 20+e edges, maximum degree two, and at most 12−e leaves of degree one *on each side*. Degree-zero leaves cause no difficulty: each consumes two of the 12−e available exterior attachments on its side.

There is a simple path of length k = ceiling((20+e)/(12−e)) starting at a point. For the 22 possible tail masks, e ranges from 4 to 7 and k ranges from 3 to 6. A cycle component has length at least ten and immediately supplies the required path. For a forest, let r and c denote the numbers of degree-one point and line leaves. The number of nontrivial path components is (r+c)/2. For odd k, if every path is shorter than k then there are at most (k−1)(r+c)/2 edges, contradicting the definition of k. Any path of length at least an odd k contains a k-edge subpath oriented from a point. For even k, if there is no k-edge path starting at a point, each point–point, mixed, or line–line path component has at most k−2, k−1, or k edges respectively. Summing the endpoint contributions gives at most ((k−2)/2)r + (k/2)c edges. This is bounded by (k−1)(12−e), again a contradiction. This orientation argument removes the need to transpose the mask.

Successive same-side leaves along this path are in opposite halves of their rooted binary tree: their two cross edges would otherwise close a cycle of length at most eight with the tree path. Leaves four steps apart are in the same half but in opposite four-leaf quarters of that half, since a four-step cross segment and a tree path of length at most four would again close a cycle of length at most eight. The rooted tree paths and cross segments have disjoint interiors.

Independent binary tree automorphisms on the two sides can therefore send the oriented path to the first k edges of

[
P_8,\ L_0,\ P_0,\ L_8,\ P_{12},\ L_4,\ P_4.
]

At each split of the balanced tree, the prescribed labels on one child all map to the same input child. This recursively defines the complete permutation on the 31 vertices of each rooted tree, while fixing the other tree, the root edge, and the four excess vertices on each side. The normalized residual mask is unchanged.

`cross_path.py` constructs and checks the entire row and column permutation for each of the 632 completed tables of the direct enumeration. Its receipt gives a hash of every emitted permutation and input path in a fixed order. The argument is a proposed strengthening of the initial normal form and has not been certified in Lean. Since fixing a path also reduces the residual automorphism group, the condition need not improve a specific backtracking strategy. The initial three-edge-only benchmark increased search for some masks. The original certificates and pinned jobs do not use the proposed strengthening.
