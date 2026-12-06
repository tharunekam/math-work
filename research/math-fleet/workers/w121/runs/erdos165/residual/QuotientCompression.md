# Rank-deficit compression through triangle-free quotients

W121 generation 30. Auxiliary deterministic theorem for the deletion-critical, rank-extremal route to Erdős 165; no asymptotic solution or priority claim. This changes the graph by contracting disjoint blocks and retaining some of their independent rank, rather than by signing edges or assuming an occupancy law.

Let H be triangle-free, with n vertices and independence number a. Let S be a puncture with alpha(H-S) <= a-t, where 1 <= t <= a. Partition S into nonempty blocks B_i, and let r_i=alpha(H[B_i]). Retain only blocks with r_i>t. Form a quotient Q whose vertices are the individual exterior vertices and the retained blocks; distinct quotient vertices are adjacent whenever at least one original edge joins their associated vertex sets. Assume Q is triangle-free. In particular the condition holds when the retained blocks are pairwise anticomplete and each has independent exterior boundary.

**Compression theorem.** There is a triangle-free graph F of independence number at most a-t and order

    n-|S| + sum_i max(0,r_i-t).

To construct F, replace each retained quotient block vertex by r_i-t pairwise nonadjacent twins; retain one copy of each exterior vertex. Between different fibers put all edges if their quotient vertices are adjacent. A triangle would project to three distinct mutually adjacent quotient vertices, impossible.

An independent set I in F projects to an independent set J in Q. If J selects no retained block, I is an independent set of H-S, so |I|<=a-t. Otherwise select a maximum independent set of H[B_i] for every selected block and the exterior vertices selected by J. The union is independent in H, by the definition of quotient adjacency. It has at least |I|+t vertices: each selected block supplies r_i vertices instead of at most r_i-t. Thus |I|+t<=a. These are all cases. The construction gives the displayed order exactly.

Write M(b)=R(3,b+1)-1, with M(0)=0. The theorem gives

    |S| >= n-M(a-t) + sum_i max(0,r_i-t).

If H is rank-extremal (n=M(a)), the first term is M(a)-M(a-t). In the deletion-critical selection of RankExtremalGrafting.md this is at least d(t)=f(a)-f(a-t), so the ordinary deletion comparison strengthens to

    |S| >= d(t) + sum_i max(0,r_i-t).

In particular if S is a rank-lowering puncture of size at most d(t)+e, every partition with triangle-free retained quotient has total recovered rank at most e. For anticomplete blocks with independent exterior boundaries, the number of blocks of rank at least t+1 is at most e, and any block of rank at least t+e+1 is prohibited. If |S|=(1+o(1))d(t) along a critical sequence, the recoverable rank is o(d(t)). These conclusions concern the whole puncture and the order at a *smaller* rank, unlike previous rank-a enlargement gadgets.

The triangle-free quotient hypothesis is essential. Take H=C5, a=2, t=1 and S={0,1,2} in cyclic order. The exterior vertices 3,4 form an edge, and H[S] is a path of rank two. The deletion cost 3 attains M(2)-M(1)=5-2=3. The single-block quotient is a triangle: both exterior vertices have a neighbor in S. Without the quotient hypothesis the claimed lower bound would incorrectly require |S|>=4. Equivalently the compressed graph has three vertices and rank one, but fails triangle-freeness. This shows why arbitrary contraction of a deletion-critical puncture cannot prove the sharp bound.

The construction also yields an exact weighted rank description: the rank of F is the maximum over independent J in Q of the sum of its fiber sizes, since the projection is independent and each such J lifts by selecting all its fibers. This formula is separate from the upper bound obtained by lifting maximum independent sets in H. Both are exact; the finite audit tests them using actual blow-up adjacency and direct independent-set enumeration, not as substitutes for the proof.

The companion standalone Lean candidate formalizes the independent weighted lift and the compression rank inequality on the quotient. The graph construction and rank-extremal order consequence above are mathematical proofs until separately kernel-formalized. Finite audit covers all labeled triangle-free graphs on at most five vertices and every partition of every puncture, with every possible positive rank decrement. It also verifies the C5 failure when the quotient is not triangle-free. No claim that a near-minimum puncture with a sufficiently compressible quotient exists in a genuine Ramsey counterexample; the exact root remains open.
