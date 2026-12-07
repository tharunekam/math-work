# A codegree-two edge at a pointed root

Write (v) for the root and (u) for a neighbor sharing two common neighbors (z,h) with it. The pair (z,h) is independent, since an edge there would complete a four-clique. Write R and S for the seven exclusive neighbors of v and u respectively, and W for the six vertices adjacent to neither. The two antineighborhoods are S ∪ W and R ∪ W. Each occurs in the 6,339-class catalogue.

For each w in W, the number of its neighbors among z,h is 10 − deg(S ∪ W,w) − deg(R ∪ W,w) + deg(W,w). The enumeration tests this value, then assigns its incidences to the same labeled z,h throughout. The neighbors in S of each of z,h form an independent set. Their two sizes sum to 13 − e(S), since the other edges in N(u) are the two edges from v to z,h. The vertex degrees of z,h separately determine each size once the W incidences are fixed. This leaves only the R × S entries. The common incidence verifier completes them and tests the physical 24-vertex graph.

For root (70,4430) the enumeration used all 165 S choices, 130,066 compatible source subsets, 592,560 embeddings and 262,971,848 labeled frames after duplicate core removal. Sixteen frames reached recursive incidence checking. Every one failed. The result covers this entire pointed pair at deficit −2.

Run `node verify-codegree-two.cjs 70 4430` and compare the record in `codegree-two-first.json`. The common row-search module still runs its original codegree-one entry point directly. Six more completed codegree-one pairs are in `negative-two-next-six.json` and can be reproduced with `node replay-negative-two.cjs negative-two-next-six.json`. All graph indices start from zero.
