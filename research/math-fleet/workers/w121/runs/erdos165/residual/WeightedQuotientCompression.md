# Exact weighted quotient compression and critical transversal obstruction

W121 generation 31; auxiliary mathematical result for Erdős 165, not a solution of the root. This refines QuotientCompression.md by sharing the loss between blocks rather than subtracting the entire rank decrement in each block.

Let H be a triangle-free graph with n vertices and independence number a. Let S be a puncture, E=V(H)-S, with alpha(H[E])<=A=a-t, 1<=t<=a. Partition S into nonempty blocks B_i of ranks r_i. Let Q be the simple quotient on these blocks and singleton exterior vertices, with an edge if any original cross-edge exists. Assume Q is triangle-free. Let R=sum_i r_i. For a set J of mutually nonadjacent block indices in Q, define q(J) as the independence number in H[E] restricted to vertices having no neighbor in any B_i with i in J. In particular q(empty)=alpha(H[E])<=A. Every J satisfies q(J)+sum_{i in J}r_i<=a: take maximum independent sets in the blocks and the permitted exterior and unite them.

For integer weights 0<=w_i<=r_i, form F(w) by replacing block i by w_i independent twins, exterior vertices by one vertex, and joining all pairs of vertices of adjacent quotient fibers. F(w) is triangle-free, even if some weights are zero. Its order is n-|S|+sum_i w_i and its independence rank is EXACTLY

    max_{J independent in Q[blocks]} ( q(J) + sum_{i in J} w_i ).

Indeed, any independent set of F projects to mutually nonadjacent nonempty fibers and an allowed exterior independent set, proving the upper bound. Conversely select all the twins of J and an exterior maximum independent set counted by q(J). Zero-weight fibers can simply be omitted from the selected set; the indicated exterior is still permitted.

Consequently, writing delta_i=r_i-w_i and D(J)=max(0,q(J)+sum_{i in J}r_i-A), the precise feasibility criterion is

    sum_{i in J} delta_i >= D(J)    for every independent J,
    0<=delta_i<=r_i, integer.

There is always a feasible vector (delta_i=r_i), and 0<=D(J)<=t. The old bound is the feasible vector delta_i=min(r_i,t); if J contains a block with r_i>=t the sum already reaches t, otherwise all its weights are lost, and q(J)<=A. The new optimal loss L is the minimum sum of delta_i under these constraints. Thus the best order among these particular weighted quotients is n-|S|+R-L. This is an exact finite characterization, not a claim of efficient optimization and not a claim about all possible surgeries.

Write M(b)=R(3,b+1)-1. Every such compression gives

    |S| >= n-M(A)+R-L.

## The exact unit-drop theorem

If t=1, demands are zero or one. Define a hypergraph on block indices whose edges are precisely independent J with q(J)+sum_{i in J}r_i=a. No edge is empty because q(empty)<=a-1. Let tau be its minimum transversal size (zero if there are no edges). Then L=tau exactly: the support of any feasible delta hits each edge, hence its cardinality and therefore the total loss are at least tau. Conversely a minimum transversal permits delta_i=1 on its vertices and 0 elsewhere, since every nonempty block has r_i>=1. The demand constraints hold. In particular if n=M(a),

    |S| >= M(a)-M(a-1)+R-tau.

When all blocks are independent, R=|S|, so tau>=M(a)-M(a-1), and hence every such quotient requires at least M(a)-M(a-1) blocks. At a deletion-critical rank-extremal counterexample this is at least f(a)-f(a-1) ~ 2ca/log a. More generally, the unavoidable loss for compressing internal edges is |S|-R, and tau>=M(a)-M(a-1)-(|S|-R). This is a constraint on simultaneous block support of maximum independent sets that use complete quotient-compatible fibers; it does not assume any occupancy law.

For a single block of rank r, the exact optimal number of retained twins is min(r,A-q({i})), with q({i})<=A. This can strictly exceed max(0,r-t) even for inclusion-minimal punctures.

## Strict example with a minimal puncture

Let H=C10, numbered 0 through 9 cyclically. Its independence number is 5: alternating vertices give five and five disjoint edges give the upper bound. Take S={0,5}. Deleting S leaves two disjoint P4 paths, rank 4; deleting either singleton leaves P9, rank 5. Thus S is inclusion-minimal for t=1. As a single block B=S its rank is 2 and its exterior boundary {1,4,6,9} is independent, so the quotient is triangle-free. Deleting the boundary from the exterior leaves edges 2--3 and 7--8, rank 2. Hence q(B)=2, A=4, and both twins can be retained. The old uniform-loss bound retains only one. The actual augmented quotient has all ten vertices and independence rank four. The original C10 is not rank-extremal at rank five; this does not contradict the extremal inequality.

For a simple instance of sharing loss across different nonempty blocks, take H to consist of three disjoint edges, S the first two edges as two blocks. Here a=3, A=2, q(J)=1 for every J, r_1=r_2=1. The unique tight edge is {1,2}, so tau=1 and one twin is retained, whereas the old uniform construction retains none. S is not minimal in this second example.

The accompanying finite audit compares the formula and loss constraints to explicitly constructed blow-up graph ranks and checks the two strict examples. The Lean module formalizes arithmetic cap/cover equivalence, exact single-fiber cap, and the unit-demand support and indicator construction at the finite-set level. The full graph-level argument above remains a mathematical proof unless separately kernel formalized. No sufficient puncture existence or asymptotic improvement is obtained.
