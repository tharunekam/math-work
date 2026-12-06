# The first order at which a 16-cycle is indispensable

The exact bounded theorem proved by `W402.Final.bounded_two_defects` supplies a cycle of length 4, 8, or 16 on every graph in the registered class on at most 21 vertices. Suppose there is no 4-cycle or 8-cycle. Then a 16-cycle exists. Label its vertices consecutively from 0 to 15. For an order at most 18 there are at most two other vertices.

The new finite computation starts from this forced 16-cycle. Both searches exhaust every possible completion under the degree hypotheses and find none through order 18. The already archived 19-vertex adjacency list in `search/short-cycle-audit.json` has two degree-two vertices, no 4-cycle, no 8-cycle, and 46 distinct undirected 16-cycles. Thus the searches identify 19 as the first order needing the third dyadic length. The lower bound in this paragraph currently has a reproducible finite enumeration. A Lean certificate for that stronger lower bound remains open.

## Fixed labelled vertices

For each order 16, 17, or 18, pad the exceptional set to have exactly two elements. If both marks are on the 16-cycle, a rotation and reflection place them at 0 and a vertex from 1 through 8. If one is outside, label the pair 0 and 16. If both are outside, label them 16 and 17. These give 8, 9, and 10 cases.

Start with just the cycle edges. For a deficient vertex of required degree 2 or 3, try every subset of new neighbors of the exact size needed to fill its degree. When an existing graph has a simple path of length 3 or 7 between the endpoints of a proposed edge, the edge would create a forbidden cycle. Exclude it and recompute the admissible remaining endpoints after each insertion. If there are fewer admissible endpoints than required, abandon that branch. The pivot with the fewest spare options is an optimization. Every true counterexample extends a branch by selecting the necessary incident edges from that counterexample. The exact searches exhausted 2,738 states at 16 vertices, 23,809 at 17 and 281,061 at 18.

## Variable vertex labels and unfixed marks

The second search begins with 16 named vertices and a capacity of 18. It chooses the marks during the search. At a deficient vertex it may close that vertex at degree two if fewer than two vertices have been closed, or it may require degree three. A closed vertex receives no later edge. For an embedding into a counterexample, use the first option precisely when the vertex has degree two in the target. Once its two target edges are present, no subsequent target edge can be incident there. If the target degree is at least three, use the other option. Previously unnamed neighbors have no labels to distinguish them, so adding the required number consecutively loses no target embedding. An additional vertex in the target need never be named unless chosen as a neighbor. This version considers all three orders at once. It exhausted 536,859 states, including 199,331 branches with too few admissible neighbors.

Run `node search/first_required_sixteen.mjs` from the worker directory. The command checks the complete fixed and variable enumerations against their recorded state counts and outputs the full per-case results. Its core path test is shared between the two searches. The marking, labelling, and elimination of vertex-count cases differ.
