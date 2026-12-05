# Exact simultaneous fiber repair under global extremality

Successor generation 2 of the W33 assignment, based on immutable worker head 61c155dfeb1f648072410ba5c10f168198ce1092. The original root remains open with one placeholder. This is a new *global* comparison, not an inference from star or individual direction normality.

Write Q_n=Q_m × Q_k. A fiber at outer address y has internal graph H_y. For each undirected outer edge yz let T_yz be the base sites x for which H retains the crossing edge (x,y)(x,z). Prescribe an arbitrary C4-free internal competitor K_y on each Q_m. Leave the original crossing edges unchanged except for deletions.

For each outer edge yz form the bipartite conflict graph C_yz=(K_y ∩ K_z)[T_yz] on base sites, where an edge xx' is present precisely if both new internal edges xx' occur in the two adjacent fibers and both old crossing sites x,x' are retained.

**Exact repair theorem.** The minimum number of crossing edges to delete to make the replaced graph C4-free is

    R(K) = Σ_(yz ∈ E(Q_k)) τ(C_yz) = Σ_(yz ∈ E(Q_k)) ν(C_yz),

where τ is minimum vertex-cover cardinality and ν is maximum matching cardinality. This holds for arbitrary square-free H and arbitrary square-free competitors, without degree assumptions.

Proof. A coordinate square has zero, one or two free axes. With two free axes it is entirely inside one competitor K_y and is safe. With zero free axes it is an old crossing-only square with possible deletions, so it is safe. With one free and one outer axis it is specified uniquely by an outer edge yz and base edge xx'. It is full before repair exactly when xx' is in C_yz. Deleting a crossing edge at either endpoint of xx' hits this square, and no other crossing block contains that crossing edge. Therefore the retained crossing sites in each block must form an independent set of C_yz, equivalently the deletions must cover its edges. The constraints for different yz are disjoint. Choosing a minimum cover in each block attains the sum; conversely every valid repair restricts to such a cover. Each conflict graph is a subgraph of the bipartite Q_m, so König's theorem identifies its cover and matching numbers.

Consequently, in **every exact global edge maximizer**, for every prescribed family of internal square-free graphs,

    Σ_y (e(K_y) − e(H_y)) ≤ Σ_yz ν((K_y ∩ K_z)[T_yz]).       (1)

Indeed a repaired competitor has the original crossing count minus exactly R(K), and the left side is the internal gain. This does not require global energy minimization. It compares changes in arbitrarily many fibers simultaneously, accounting for all possible new mixed squares with their exact minimum boundary cost. For a fixed fiber y alone, use K_z=H_z for z≠y. Other crossing blocks then have no conflicts because the original graph was square-free.

## Two sharper global tests

Let F_y ⊆ E(K_y) be any internal deletions. Applying (1) to K_y minus F_y gives

    Σ_y (e(K_y) − e(H_y))
       ≤ Σ_y |F_y| + Σ_yz ν(((K_y − F_y) ∩ (K_z − F_z))[T_yz]).   (2)

Minimizing the right side over all F_y is the **exact** minimum number of deletions from the proposed internal edges and the original crossing edges together: every deletion set splits into an internal part F and a crossing part, and conditional on F the repair theorem is exact. The problem is a coupled cover of mixed squares, not merely independent directional normality. It allows a single internal deletion to repair several outer blocks.

For a single fiber define G_yz=H_z[T_yz] for its neighbors z and B_y=∪_z E(G_yz). Every edge of B_y is forbidden to an internal competitor if all crossings are kept; no such edge is in H_y. Let E_m=m 2^(m−1), let e_m be the square-free maximum in Q_m, and put ρ_m=e_m/E_m for m≥1. Exact global extremality implies

    e_m − e(H_y) ≤ min( ρ_m |B_y|, Σ_(z∼y) ν(G_yz) ).          (3)

The second bound follows from (1) with any maximum K_y and monotonicity of matching number under taking a subgraph. For the first, choose a uniform cube automorphism of a maximum K_y. Its expected intersection with B_y is ρ_m|B_y| by edge transitivity. Delete precisely those internal edges; all other internal edges and every original crossing edge can be kept without a mixed square. Global extremality bounds the expected internal gain. This proof also shows H_y is an exact maximum among square-free subgraphs of the allowed base edge set E(Q_m) minus B_y when its exterior is fixed.

These improve the parity-gated bound whenever the conflicts are sparse or have small covers, and are valid even when the retained boundary is large. In (1), ν(C_yz)≤floor(|T_yz|/2); the matching expression distinguishes which boundary sites can actually participate in a new square. In particular, if an internal square-free candidate changes an empty fiber to a 3-edge path on a Q2, global maximality requires matching cost at least three over its neighboring blocks. The same necessary test can be applied simultaneously to any collection of fibers containing the empty rectangles from the verified defect route.

## Exact finite replay and review

An independent exhaustive check on Q3 enumerates all 2,902 square-free original graphs (8 of size 9) and all legal internal competitors for free dimensions 0, 1, 2. For each distinct original crossing mask and internal competitor, it compares the sum of exact per-block covers with brute force over **all subsets of original crossing edges**, tests the repaired graph directly against every face, and checks every global comparison. The counts are in fiber-repair-checks.json and the replay script is check_fiber_repair.py. This verifies the finite instances by two different deletion decompositions, not an asymptotic extrapolation. The geometric proof above checks all three square types and the necessity and sufficiency of the independent crossing constraints. A separately assigned independent mathematical reviewer has not been obtained in this session.

The pinned candidate BoundaryRepair.lean extends the already-checked CutReplacement.lean byte prefix. It targets the exact single-subcube square-specific repair criterion (iff) and the global cardinality bound with the **actual** repair loss. The multi-fiber matching/cover minimization and the averaged bound (3) are ordinary mathematics here, not claimed to have a Lean receipt. The new Lean source is a pending exploratory check, not an official root proof.

## Remaining mathematical bridge

A profitable comparison must find a family K_y for which the left side of (1) or (2) exceeds its right side in a hypothetical fixed-positive-surplus maximizer, or show that the resulting constraints force D_+=o(n²2^n). The old near-open-direction estimate and empty-rectangle supersaturation do not by themselves provide such a family. There is no inequality here asserting small matching cost for every dense graph; the private-blocker examples specifically warn against that leap. Neither restricted finite checks nor the exact repair characterization establish the unrestricted root. No original theorem submission or READY_FOR_PUBLISH packet is warranted.
