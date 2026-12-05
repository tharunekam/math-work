# Rectangular intervals over odd fields

Let q be an odd prime power, k≥4 even, and k+1≤t≤q. Every order in
[tq,tq+t+1] has a simple k-regular four-cycle-free graph.

Choose t distinct columns of the affine host over GF(q) and order them
cyclically. Between columns at cyclic distance 1,…,k/2 lift the complete
affine perfect matching. Each old vertex has exactly k neighbors. This
choice includes each consecutive pair and all three edges of any
three consecutive columns. All switches use the same host as in
CONSTRUCTION.md. In the following each center is adjacent only to
endpoints of deleted edges in its own column.

To add 0≤r≤t centers, pair consecutive selected columns. In each pair
remove k cross-matching edges and attach their endpoints to the assigned
centers. When r<t is odd, the last selected column has an unselected
neighboring helper b. The reflection z↦b²−z on that helper has
(q−1)/2 distinct two-element orbits. Use k/2 of them, remove all k
cross edges to their endpoints, put in those reflection edges and
give the k selected-column endpoints their center.

For r=t odd reserve the final three consecutive columns for their
triangle of perfect matchings and pair all earlier columns. As in
CONSTRUCTION.md, the three matchings give one triangle and (q−1)/2
six-cycles. Choose any k/2 of the six-cycles and remove one alternating
perfect matching from each. Exactly k vertices in each of the three
columns now attach to its center.

For r=t+1, connect a new pole to exactly k of the t centers. If t is
even, choose the k pole-neighbor columns in consecutive pairs and
pair the other t−k columns as well. Remove k−1 cross edges in a pair
with pole adjacency, and k in a pair without it. All centers and the
pole thus have degree k. If t is odd, reserve three consecutive columns
as before. Among the other t−3 columns pair k−2 pole-neighbor columns
and t−k−1 ordinary center columns. In the triple, select k/2 six-cycles
as before but retain one of their alternating matching's edges between
the first two columns. Give both their centers pole adjacency. They have
k−1 old neighbors, while the last center has k old neighbors. This
gives k pole neighbors in total and completes the endpoint proof.

This paper theorem interpolates intervals between consecutive multiples
of q for a prescribed even degree. When these intervals leave a gap
before the next value (t+1)q, it has at most max(0,q−t−2) orders. For
t=q and k=q−1 the odd-field verifier in CONSTRUCTION.md covers all the
switch types, including the pole. The separate ZERO_BAND.md verifier
also runs the even-t rectangle at odd field sizes 5, 9 and 17.
