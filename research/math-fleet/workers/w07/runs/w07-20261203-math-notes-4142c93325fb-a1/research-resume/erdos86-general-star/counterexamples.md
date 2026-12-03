# Strict single-star optima of positive defect in Q₂₃ and Q₅₂

There is a spanning square-free subgraph of Q₂₃ in which every vertex has degree 9, every nontrivial feasible single-star replacement makes the objective lex(E,−D) strictly worse, and D = 2,097,152. The graph has 77,594,624 empty squares and 75,497,472 squares with exactly two opposite edges. A more symmetric construction in Q₅₂ has degree 13 and D = 78·2⁵². Either example disproves the all-dimension single-star sign implication. The original Erdős density problem and the Q₆ and Q₇ sign questions remain open in this audit.

## Edge rule and proof for Q₂₃

Use nine groups of cube coordinates. Coordinate (i,a) in group i is indexed by a row position a, starting at zero. The row entries identify cliques and are separate from the position labels.

| Group i | Row, in order starting at position 0 |
| --- | --- |
| 0 | 0, 3, 4, 5 |
| 1 | 1, 3, 6, 7 |
| 2 | 2, 4, 6, 8 |
| 3 | 3, 2 |
| 4 | 4, 1 |
| 5 | 5, 8 |
| 6 | 6, 0 |
| 7 | 7, 2 |
| 8 | 8 |

The 23 coordinates have group sizes 4,4,4,2,2,2,2,2,1. The position labels of each group form a binary vector space under bitwise exclusive-or, denoted ⊕. Set Aᵢᵢ=0. For distinct rows i,j sharing an entry c, let Aᵢⱼ be the position of c in row i, and Aⱼᵢ its position in row j. Distinct rows share at most one entry by inspection. For disjoint rows, set Aᵢⱼ=1 if row i has more than one entry, and otherwise set it to 0. Use the same rule with i,j interchanged for Aⱼᵢ. At least one of Aᵢⱼ and Aⱼᵢ is nonzero, because the first entry in each row is its own index and there is only one singleton row.

For a vertex x let pⱼ(x) be the parity of all its bits in group j. In group i retain just the edge in direction (i,Lᵢ(x)), where

    Lᵢ(x) = ⊕ over j such that pⱼ(x)=1 of Aᵢⱼ.

An edge in group i has the same Lᵢ at both endpoints because Aᵢᵢ=0. Thus the rule gives an undirected graph of degree 9 at every vertex.

A square in two directions of the same group cannot be full because only one direction of that group is selected at each vertex. For a square in distinct groups i,j to be full, the active label in group i would have to agree across the j-direction, and the active label in j would have to agree across the i-direction. This would require Aᵢⱼ=Aⱼᵢ=0, which the construction excludes.

### All replacements of a star

At a fixed center x, two directions conflict if the other two edges of their coordinate square are both present. A replacement T of the incident edges is square-free precisely when it contains no conflicting pair. Write the label of coordinate (i,a) at this center as a′=a⊕Lᵢ(x). The current star uses a′=0 in every group. Distinct directions of one group never conflict because their two distinct labels cannot both equal Lᵢ(x), even at a neighbor in that group. In different groups i,j, normalized directions a′,b′ conflict exactly when

    a′=Aᵢⱼ and b′=Aⱼᵢ.

Indeed the outer i-edge sits at a neighbor in group j and the outer j-edge at a neighbor in group i, shifting their active labels by the respective coefficients.

For c=0,…,8, collect the normalized directions (i,a′) with c at position a′ in row i. All members of this collection conflict pairwise by construction. These nine cliques partition the 23 directions. Each contains one current direction, namely the zero position of row c. Every feasible replacement therefore has at most nine edges.

For any square-free subgraph of Qₙ with degree function d and E edges, counting individual squares gives

    D = 2^(n−2)·binom(n,2) − (n−1)E + Σₓ binom(d(x),2).

The contribution from a square with k edges and t adjacent pairs is 1−k+t. Summing proves the identity. Suppose a different replacement preserves all nine edges in total degree at the center, removing k old incident edges and adding k new ones. Each of the k removed neighbors goes from degree 9 to 8, and each of the k added neighbors goes from degree 9 to 10. All these neighbors are distinct. The change in D equals k·(9−8)=k>0. Thus every change loses edges or increases D at equal edge count.

For an r-regular square-free cube subgraph the identity simplifies to D/2ⁿ=((n−2r)²−n)/8. With n=23 and r=9 this is 1/4, as asserted.

## Symmetric Q₅₂ example

Take 13 groups indexed by the residues modulo 13, each with four sibling directions labeled 0,1,2,3 under ⊕. Give the four offsets 0,1,3,9 these four labels in that order. Every nonzero residue occurs exactly once among the twelve ordered differences of distinct offsets. Thus each pair i,j lies in a unique translate of the four offsets. If it is the translate with origin c, put Aᵢⱼ equal to the label of i−c, and Aⱼᵢ equal to the label of j−c. Keep Aᵢᵢ=0 and use the same parity rule for edges. Each translate has exactly one zero offset, so the graph is square-free.

At each center, each translate c gives the four mutually conflicting normalized directions (i,label(i−c)) for i in the translate. Every normalized direction is in exactly one such four-set, since c is determined by i and its offset. Every distinct pair of groups specifies exactly one conflict, which has already been accounted for in its translate. Hence the entire conflict graph is 13 disjoint copies of K₄. The same star and regular-degree proof gives D/2⁵²=((52−26)²−52)/8=78 and strict optimality.

## Independent finite checks

The proofs above do not use exhaustive search. For Q₂₃, the Python verifier constructs the original retained edges at each of the 512 possible group parity states. For each pair of original directions it checks the four edges of the corresponding face and builds the actual conflict relation. It checks every member and every pair of the proposed clique partition against that relation. Every state represents 16,384 cube vertices. Dividing the face count by four accounts for the four appearances of each square.

The separately written C++20 verifier for Q₅₂ checks the analogous 8,192 states, each representing 2³⁹ vertices. It recovers all conflict components from the actual outer edges without supplying the clique partition and checks that every component is a K₄ with one original selected edge. At each vertex it directly counts 429 empty faces, 117 opposite pairs, 546 singletons, 156 adjacent pairs and 78 triples. The total difference is (429−117)·2⁵²/4 = 351,280,770,934,898,688.

Run from this directory with assertions enabled in Python.

    python3 -I -S verify_q23.py
    g++ -std=c++20 -O2 -Wall -Wextra -Werror verify_q52.cpp -o verify_q52
    ./verify_q52

Expected output is recorded in verified-q23.log and verified-q52.log. These constructions test the stated one-vertex objective against every feasible star replacement. They supply no extremal edge-count claim.
