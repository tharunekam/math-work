# Dyadic cycles and deletion robustness in abelian-offset bipartite graphs

December 6, 2026. Auxiliary Erdős 64 research on the existing disjoint W405 support branch. This does not claim a registered step, alter the registered repair, or claim literature novelty. Credit WispiANt's prior reduction and Daniel Garcia's earlier computation (arXiv:2609.04686). Hand proof plus actual native Python checks; no Lean acceptance.

## A 16-cycle in every three-offset obstruction

For any abelian group A, write B(A,S) for the bipartite graph with vertices L_x,R_x (x in A) and edges L_x--R_(x+s) for s in a finite set S of distinct offsets. Translating S by a fixed element only relabels the right side. Suppose S={0,a,b}. The previously proved exact short-relation criterion, in the parent directory at commit 28c5a25385fde4943673dd0cd17a29d9d7704e66, says that no C4 or C8 implies that the map (u,v) -> ua+vb has no nonzero kernel vector of norm max(|u|,|v|,|u+v|) at most four. It also proves |A|>=19 for finite A.

The following alternating universal coordinates are an explicit 16-cycle; map (u,v) to ua+vb on its indicated side:

    L(0,0), R(0,0), L(-1,0), R(-1,0),
    L(-2,0), R(-2,0), L(-3,0), R(-3,1),
    L(-3,1), R(-3,2), L(-3,2), R(-2,2),
    L(-2,1), R(-1,1), L(-1,1), R(0,1), L(0,0).

On each side all eight coordinate pairs are distinct. The ranges of u and v are contained in [-3,0] and [0,2]; the ranges of u+v are [-3,0] on the left and [-2,1] on the right. Hence every same-side difference has norm at most three, so the map remains injective on both eight-element sets. Successive right-minus-left coordinate differences are (0,0),(1,0),(0,1), with multiplicities 6,6,4. Thus all sixteen edges exist and the cycle remains simple. This argument applies to infinite groups too.

Consequently every abelian-offset bipartite graph with at least three offsets has a cycle of length 4, 8 or 16: choose any three offsets and normalize them. The sharper 16 conclusion holds already whenever the normalized triple has no nonzero relation of norm at most three. In the C4/C8-free triple every edge belongs to a 16-cycle: translate this cycle by a group element to align an occurrence of its offset label with the given edge.

For a finite group of size n with no C4/C8, take the n indexed translates of the displayed cycle (distinctness of translates as unindexed cycles is not needed). Each edge belongs to exactly 6, 6 or 4 of these indexed translates according to its label, because translation is uniquely determined by its left endpoint and the label occurrence. Each vertex is in exactly eight indexed translates. Deleting e arbitrary edges and v arbitrary vertices removes at most 6e+8v translates. Thus if 6e+8v<n, a C16 survives. In particular n>=19 guarantees a surviving C16 after deletion of any three edges, or any two vertices. More generally every three-offset graph with n>6e+8v retains a C4/C8/C16 after such deletions: if a C4 or C8 already exists, its translates meet each given edge in at most four indices (a matching label cannot occur consecutively) and each vertex in at most four indices. For infinite A every finite set of deleted edges and vertices can be avoided.

## Exact balanced six- and eight-cycle census

For any finite abelian group of size n and d distinct offsets, label edges by their offsets. Call a cyclic word balanced if its alternating plus and minus label multisets coincide. This is independent of the starting vertex or orientation.

Every balanced six-cycle uses exactly three different labels, once on each alternating side. Indeed a cyclic nonbacktracking word using at most two labels cannot have equal plus/minus multisets: if two successive plus labels differ, the intervening minus label must differ from both. With three labels the minus label between successive plus labels is forced to be the third label. Conversely all 3! ordered plus triples with this forced minus sequence close by commutativity. The word is cyclically nonbacktracking, and any same-side vertex repetition in six steps would force an immediate backtrack (shorter cyclic separation at most two). So for each three-element offset set there are 6 oriented balanced six-cycles from a fixed left vertex and exactly 3 unoriented ones. An edge of a fixed label lies in exactly 2 such cycles for each triple containing the label (choose that label as first edge and orient the cycle uniquely).

For eight steps, a balanced word with at most two labels is impossible by the same argument. With three labels its plus multiset is A,A,B,C. Up to rotation, reversal and interchange of B,C, its plus order is A,A,B,C or A,B,A,C. In the former, the three differing adjacent plus pairs force intervening minus labels C,A,B, while the remaining minus is B or C; A cannot occur twice. In the latter, all minus labels are forced to be C,C,B,B, so A never occurs. Thus a balanced eight-cycle requires four different labels, each used once on each alternating side.

For a fixed four-element set and ordered plus sequence p_0,p_1,p_2,p_3, the minus between p_i and p_(i+1) must be p_(i+2) or p_(i+3) (indices modulo four). For the minuses to be a permutation, these choices must be uniform: a type-3 choice immediately preceding a type-2 choice would repeat a label, and any mixed cyclic sequence has such a transition. There are exactly two minus sequences. Each yields a closed cyclically nonbacktracking eight-walk. In a C4-free simple graph it must be simple: any same-side repetition has cyclic distance two or four, creating an immediate retracing or a cyclically nonbacktracking closed four-walk, the latter necessarily a simple four-cycle. Thus there are exactly 4!*2=48 oriented words from a fixed left vertex, or 24 unoriented cycles containing that vertex, for every four-element subset. An edge of a given label lies in exactly 3!*2=12 of these cycles per subset containing that label, because the edge can be chosen as the first step from its left endpoint in exactly one orientation of each cycle through it. The involution L_x <-> R_(-x) exchanges the sides and preserves labels.

Writing C(d,k) for the binomial coefficient, the exact finite graph counts are therefore:

- Balanced C6: n*C(d,3) cycles, 3*C(d,3) at every vertex, 2*C(d-1,2) at every edge. No C4-free hypothesis is required for this count.
- Balanced C8 in a C4-free graph: 6*n*C(d,4) cycles, 24*C(d,4) at every vertex, 12*C(d-1,3) at every edge.

These count balanced cycles only; additional unbalanced cycles may exist. In particular any C4-free abelian-offset graph of degree d>=4 contains C8. The same existence conclusion for infinite groups follows from the explicit balanced words. In the finite C4-free case, removing e edges and v vertices destroys at most 12*C(d-1,3)*e + 24*C(d,4)*v balanced C8s. A C8 survives whenever (8/d)*e + 4*v < n. The C4-free condition implies n>=d(d-1)+1, since all ordered differences of distinct offsets must be different (a repetition gives a closed nonbacktracking four-walk, hence C4). For d=4, n>=13, so any six edges, or any three vertices, can be removed while retaining a C8.

## Native reproducibility and scope

Ran python3 -I verify.py, exit 0 in 11.12 seconds. The actual stdout and timing are native-summary.json and native-time.txt. The verifier considered 11,357 normalized offset pairs in 54 explicit group presentations. For all 3,720 relation-free pairs it independently checked absence of C4 and C8 by actual simple-cycle DFS (translations make testing a fixed left root sufficient), verified 123,582 indexed translates of the explicit 16-cycle and checked exact per-edge multiplicities. Separately it enumerated actual balanced six- and eight-cycles at a fixed vertex for 504 deterministic sample graphs with 4, 5 or 6 offsets, checking every edge incidence. The sample sets are not an exhaustive classification of all offset sets. The optional --details flag reproduces the exact sample list and its digest.

Source SHA256 9393d1671c61f23d4ab1d40df3ad711063450d8d840f14cb0aca0f29d19d6239; native-summary.json SHA256 f665c8ec17b61daeef3e80a0504dca5a4b67d7a73fd05942af5093c9c972e106; native-time.txt SHA256 087ee9131647c7f76fd00a89d5b636a62d78c286017f1e98ae296711d2eda639. These results concern a structured graph family, not all minimum-degree-three graphs, and do not settle the registered W405 or W141 bounded steps. No new official run, submission, or ownership change is involved. The live registered W405 repair remains on its original branch.
