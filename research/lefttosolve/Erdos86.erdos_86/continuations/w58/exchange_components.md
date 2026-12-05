# Robust exchange between arbitrary extremizers via chosen full-square witnesses

A new written theorem, extending the four-choice pivot product to arbitrary pairs of globally optimal graphs and to the absolute cofinal facet deficits. This is not a solution of the exact root.

## Selected-witness exchange graph

Let H,J be square-free subgraphs of a finite cube (or any finite ground set with forbidden edge subsets). Let C=H∩J, A=H\\J, B=J\\H, U=H∪J, and let M be the maximum feasible edge count. Put d_H=M−|H| and d_J=M−|J|. Every full coordinate square F of U meets both A and B, as neither H nor J contains F. For each such F choose **arbitrarily** one a_F∈F∩A and one b_F∈F∩B. Make an undirected bipartite graph G with vertex classes A,B, including the edge a_F b_F for every full F. Duplicate selected pairs cause no problem. Include all isolated vertices.

For any subset X⊆B, H+X−N_G(X) is square-free. Indeed a newly full square would lie in U and have its selected b_F in X, but then its selected a_F is in N_G(X) and was removed. Thus |X|−|N_G(X)|≤d_H. Symmetrically |Y|−|N_G(Y)|≤d_J for all Y⊆A. By the deficiency form of Hall's theorem, **every selection of pairs** admits a matching missing at most d_H vertices of B and at most d_J vertices of A. In particular, for exact global optimizers, every such selected graph has a perfect matching. No choice of pairs optimized for Hall is necessary.

This is stronger than matching on the graph containing all possible pairs: the conclusion survives an adversarial choice of a single pair per full square. A matching maps differing edges across an actual full square of the union, but its two edges need not be parallel. This is a different transport from the one-axis missing-root pairing.

## Independent exchange components and exact total imbalance

Let P be the connected components of the selected graph. For any subcollection T⊆P, replace the A edges in those components by the B edges in those components, keeping C and leaving all other components as H. The resulting graph K_T is feasible. For a full square of U, its selected pair lies in one component, so at least one member of that pair is absent from K_T, whichever choice was made for that component. A square not full in U cannot be full in K_T.

Write g_P=|B∩P|−|A∩P|. Then |K_T|=|H|+sum_(P in T) g_P exactly. In particular

    sum_P max(g_P,0) <= d_H,
    sum_P max(-g_P,0) <= d_J.

The second bound is the same argument from J. At exact global optimality every component is balanced and all 2^|P| independent component variants are global optimizers. This remains valid even when a full square contains additional edges in other components. Unlike decomposing the graph joining all cross-color pairs, this construction can choose one witness pair per square to split more components. There is no proof here that the components can always be small. For near-extremizers the displayed gain identities bound the total positive and negative imbalance, not merely the imbalance of each component.

## Secondary objective: exact expected empty count

For global H,J, independently choose H or J on each component with equal probability. For a face F, if F meets C, or if some component contains both an A-edge and a B-edge of F, then F never becomes empty. Otherwise let r(F) be the number of components meeting F∩(A∪B). Its empty probability is exactly 2^(-r(F)), including r=0 when F is already empty in U. This follows because each meeting component must choose a unique one of its two states to omit the incident edges of F, and the choices are independent.

Subtracting (E(H)+E(J))/2, where E counts geometric empty squares, gives the identity

    E_average - (E(H)+E(J))/2
      = sum_{mixed consistent F} 2^(-r(F))
        - sum_{one-sided F} (1/2 - 2^(-r(F))).

The sums exclude faces meeting C. A one-sided F meets U in a nonempty subset of only A or only B. A mixed consistent F meets both colors but no component contains both. Faces of neither type contribute zero. If H and J both minimize E among global optimizers, the left side is nonnegative. Thus for **every** selected-pair component system the one-sided empty-face benefit is bounded by the mixed consistent penalty. More generally the same constraint for every independent set of component biases gives a multiaffine polynomial inequality (the probability factors for each face are the appropriate biases or their complements). The equal-bias formula does not yet control the penalty.

## Cofinal robustness under coordinate deletions

Take H a global Q_n optimizer on the cofinal absolute facet-stability subsequence, and J any coordinate translation of H. Translation preserves directional counts, and for every frozen set S it permutes the S-facets, preserving the sum of their absolute deficits. Let H_y,J_y be the graphs on each S-facet. Apply the selected-witness theorem separately in every facet (only the full squares internal to those facets are used). Each difference edge outside directions S belongs to exactly one facet. For **any** chosen full-square pairs in these facets, the union of the resulting matchings leaves at most

    sum_y (M_(n-|S|) - e(H_y)) = 2^(n-1) D_S

unmatched B-edges outside S, and the same bound for A-edges, where D_S is the normalized aggregate deficit from cofinal_facet_stability.md. Likewise the total positive and negative component imbalances on the facet exchange graph are bounded by these sums. For good S of growing bounded size, D_S≤a+|S|τ=o(1), so this loss is o(2^n) in absolute edge units, not merely o(n2^n). This statement also works for arbitrary H,J with their respective absolute S-facet deficits, without translation. It gives a joint multi-axis exchange certificate with robust deletion of directions, not just a choice of an intersection matching for one direction.

For translations of an empty-minimizing optimizer H, J is also empty-minimizing, so all full-dimensional selected-component systems satisfy the secondary inequality. A remaining route is to use robust selected-pair matchings to choose components splitting most one-sided nonempty translates of empty faces, while suppressing the mixed consistent penalty. The theorem gives no such component size or penalty estimate yet; it must not be read as an unconditional sparse-witness result.

## Verification

The independent integer replay constructs actual cube edge masks and enumerates all Q3 maxima and near-maxima pairs (plus all Q3 square-free graphs paired with a fixed maximum), and all eight Q4 maxima paired with each other and one-edge deletions. Q3 and Q4 upper bounds M=9,24 follow by summing their coordinate square edge counts, every edge counted n−1 times. For each tested union the replay chooses full-square pairs exhaustively when the selection count is at most 256, otherwise samples 32 deterministic evenly spaced mixed-radix choices. It independently computes maximum bipartite matchings, checks both deficiency bounds, computes components and checks the exact gain variant. For exact optima it enumerates every component switch variant, verifies square-freeness and exact edge count, and compares both the empty expectation and its signed decomposition with direct counts. The local replay passed. The branch-triggered exact replay and a separate abstract Lean helper require actual pinned verdicts. The graph interpretation remains written mathematics, not a Lean proof of the root.
