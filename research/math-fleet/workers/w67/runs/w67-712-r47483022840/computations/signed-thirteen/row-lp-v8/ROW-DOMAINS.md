# Necessary outgoing rows for case 7210

The file domains-7210.json gives all thirteen labelled outgoing-row domains produced by the exact integer filters in model.js at tree 47b42cf869ea3be295e4a08d54e6209cd75636ce. Bit j in a mask denotes the arc from the row centre to j. Opposite arcs and compatibility between rows still require enforcement by the consumer.

The target has thirteen vertices, ordinary count 166, five designated holes and signed score F=E−H=161. Its signed degrees are 38 at vertices 0 and 1 and 37 elsewhere. All full rows have size at most seven by the analytic eight-row argument at tree 1963480e0bbd5c788e66b8c05b79e6cd75c993a3.

## Exact row filters

Each mask excludes its centre, contains at most seven destinations and creates no fork on a designated hole. Its C(d,2) source forks cannot exceed the prescribed total incident fork count 66−r_u−2h_u. For every destination v, its d−1 forks through pair uv cannot exceed the exact interval upper bound for that pair. Every pair of destinations needs capacity for its one source fork.

The signed pair variable q_ij=c_ij−h_ij satisfies sum over j unequal to i of q_ij=2r_i. The model propagates integer interval bounds from these equalities and all removed subsets of sizes two through six. For a removed subset X, the exact identity is
q(X)=F(X)+F(V minus X)−F(V)+sum of r_i over i in X.
The ordinary-cap table and its prerequisites are retained in model.js and the earlier row-LP packet. The updated twelve-point two-hole cap is 125, proved in the independent E126/H2 packet at tree 417a14677e779c1d62deef60b2b6079b085060dd.

## Twelve-point restriction

Deleting vertex 12 leaves signed degree 31 at every remaining vertex because q_i12=r_i−31 is fixed by the propagated pair intervals. Its ordinary count is 127, signed score is 124 and its three holes are the disjoint triples {0,1,3}, {4,5,6}, {7,8,9}. The isolated vertices are {2,10,11}.

Write q_ij=c_ij−h_ij and delta_ij=6−q_ij inside this restriction. Every delta row sums to 4. Deleting a pair leaves signed score 62+q_ij. If either endpoint belongs to a hole, the ten-point deletion has one or two holes, with ordinary cap 69 or 70 respectively. In both cases q_ij is at most 6. If both endpoints are isolated, the deletion has three holes and ordinary cap 72, giving q_ij at most 7. Thus delta is nonnegative on every pair meeting a hole and is at least −1 on isolated pairs.

For an arc u→v from a row of size d, the pair fork count is at least d−1. It is exactly 10−q_uv−2h_uv. Consequently delta_uv is at least d−5+2h_uv.

If u belongs to a hole and d is at least 6, its outgoing pairs contribute at least d(d−5), which is at least 6, to a delta row whose total is 4. All its other pairs are nonnegative. Therefore every supported row has size at most 5.

If u is isolated, only its two pairs with the other isolated vertices can have negative delta. A row of size at least 7 contributes at least d(d−5)−2, exceeding 4. An isolated row of size 6 attains the lower bound 6−2=4. Equality forces both other isolated vertices outside its row, both associated delta values equal to −1, every destination delta equal to 1 and all remaining delta values zero.

The exported lists impose supported local size at most 5, isolated local size at most 6 and the stated exclusion of the other isolates when local size equals 6. The pending independent census excluding isolated codegree 7 is separate from this packet.

## Validation and scope

The full model accepts the explicit cyclic 5/4/4 positive control, with all 19,392 generated inequalities satisfied. Five small solver controls include three exact integer infeasibility certificates. The present mask generation uses exact integer arithmetic throughout. The native executor remains unavailable. A generic Lean combinatorial bridge for the analytic eight-row theorem is still pending.
