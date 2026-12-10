# Temporal cut localization of recycled deletions in actual one-pass trajectories

Written mathematics and independent finite integer replay. The existence of a near-neutral coverage trajectory is NOT assumed proved.

Let n>=3, K=2^(n-1), E=nK, and use the fixed price Phi=e-mu Z with mu=4 lambda/(n-1). Let G_0,...,G_n be any square-free trajectory designating each coordinate exactly once, with additions permitted only in the designated direction. Horizontal deletions may be arbitrary. Let pos(j) in {0,...,n-1} denote the step at which j is designated. For a horizontal deletion in direction j at step u, call it recycled if pos(j)<u and first-touch if pos(j)>u. All physical deletion events, including re-deletion of a formerly restored edge, are counted separately.

## A temporal cut bound, valid also after the last visit of a repeated direction

At boundary t, put S={j:pos(j)<t}, A=G_t, B=G_n, d_j=e_j(A)-e_j(B) for j in S, Delta=e(B)-e(A), Gamma=Phi(B)-Phi(A). No direction in S can gain edges after the boundary. Thus d_j is exactly the number of future deletions in row j, and D_t=sum_{j in S}d_j counts precisely the recycled deletion events crossing that boundary.

Let delta_j(A) denote the sum of the two priced j-facet deficits at A, using the same normalized price in Q_(n-1), as in priced_cross_axis_first_touch.md. Write C_t for the number of A-empty squares with one direction in S and one outside S. Every A-empty face with both directions in S remains empty, since neither can gain edges. Consequently
    sum_{j in S}(Z_j(B)-Z_j(A)) >= -C_t.
Indeed a disappearing empty face of A meeting S must use one direction outside S, and is charged once. By the exact facet identity (1) of the first-touch proof, summed over j in S,
    D_t <= sum_{j in S} delta_j(A)
         + [|S| (Delta-(n-1)Gamma)+4 lambda C_t]/(n-2).       (1)
This requires neither neutrality nor literal repair, nor a matching support. More generally it holds for the subset of axes with no future designations in a trajectory with repeated visits. The sum of all initial facet deficits at A equals (n-1)E(V_(n-1)-Phi(A)/E), so the partial sum is bounded by that expression.

At zero price, for a trajectory entirely at an exact unrestricted maximum, Delta=Gamma=0. Set a_n=(n-1)(V_(n-1)(0)-V_n(0)). Then D_t<=a_n E uniformly at every boundary and for every such trajectory. At cofinal n with a_n->0 this is o(E). Unlike the preceding first-touch result, it controls already-processed rows, but only across a fixed boundary.

For fixed positive differentiability price, at exact priced maxima the same argument gives limsup max_t D_t/E <= lambda v_lambda along the cofinal gap subsequence: Gamma=0, |Delta|/E is at most the uniform exposed-face density spread tending to zero, and C_t<=Z(A). For uniformly absolute-near-optimal prefixes (raw deficits <=epsilon_n K), an extra at most O(epsilon_n) appears from the total facet deficits and |Gamma|. This is not a vanishing bound at a fixed price unless v_lambda=0.

## Weighted temporal lag identity and localization

For a recycled event at step u in row j its lifetime across integer boundaries is exactly u-pos(j): it crosses t=pos(j)+1,...,u. Summing gives the exact identity
    sum_t D_t = sum_recycled_events (u-pos(j)).
At cofinal exact unpriced maxima, the number of recycled deletions with lag at least L is at most n a_n E/L. In particular for any fixed fraction of the order, the corresponding long-range recycled deletion mass is o(E). This does not bound short-range recycling.

There is a stronger actual graph conclusion. Partition the direction order into consecutive blocks of length at most L, with at most ceil(n/L)-1 internal boundaries. Every recycled deletion between distinct blocks crosses at least one boundary, so its total mass is at most sum over these boundaries D_t <= ceil(n/L)a_n E. Every cross-block first-touch deletion is already bounded by D_pre<=a_n E (first-touch theorem). Thus the total cross-block deletion mass is at most (1+ceil(n/L))a_n E. This is uniform over all exact neutral one-pass trajectories. Choose L=ceil(n sqrt(a_n+1/n)), capped at n: L=o(n) cofinally, and this bound is o(E). One may use any partition with o(1/a_n) boundaries when a_n>0.

Let W be the set of physical edges deleted at least once in a block different from the one containing their own direction. Its cardinality is at most that mass, even if an edge is deleted twice. Remove W from every G_t to obtain H_t=G_t minus W. These are actual square-free graphs. At a step in block B, additions were originally confined to its designated direction, and any deletion outside B was in W. Therefore H_t and H_(t+1) agree on every row outside B. For every t, e(G_t)-e(H_t)<=|W| and Z(H_t)-Z(G_t)<=(n-1)|W|, because each cube edge lies in exactly n-1 squares and every newly empty face lost at least one edge in W. The normalized vacancy error is at most 4|W|/E. The raw score error is at most (1+4 lambda)|W|.

Hence every exact neutral one-pass trajectory at cofinal unpriced maxima can be pruned into a near-extremal trajectory supported on consecutive o(n)-axis blocks, with o(E) total edges removed uniformly over the trajectory, preserving any final vanishing-vacancy property. The two endpoints are approximated as actual graphs, not just by density. It follows also that a single global temporal cut cannot witness macroscopic recycled mass; any such mass must be localized on a sublinear time scale. This is a necessary structure theorem, not the existence of a coverage-producing neutral trajectory. No bound on total within-block recycling follows. At positive fixed price (1) only supplies the nonvanishing price-scaled bound, so the same o(n)-block conclusion is not claimed there.

## Replay scope

Exhausts Q2 and Q3 square-free input masks, all direction orders in Q3; Q4 samples deterministic graphs plus the complete eight-maximum census. Tests five rational prices, one random literal trajectory per order and one neutral trajectory per price, chosen by maximizing recycled deletion in each step among tried masks (all masks and deletion labels in Q3; all masks with deterministic labels on Q4 maxima; three masks on other Q4 samples). All interval charges, exact lag identities and all consecutive partitions of each tested trajectory are checked, including actual pruned graph changes and vacancy budgets. It is not an exhaustive census of trajectories or Q4 graphs. Exact output: {"schema":1,"graphs":{"2":15,"3":2902,"4":40},"q4_exact_maxima":8,"prices":[[0,1],[1,8],[1,4],[1,1],[3,1]],"trajectories":183720,"neutral_trajectories":91860,"global_neutral_trajectories":1200,"boundaries":744480,"axis_checks":1140720,"positive_tail":134542,"positive_neutral_tail":90717,"positive_global_neutral_tail":0,"lag_checks":183720,"partitions":773280,"block_only_checks":2396640,"positive_crossblock":268428,"vacancy_checks":2396640,"neutral_candidates":6122730}.

No root solution or kernel certification is claimed. A next step is a block-local coverage construction with score loss o(block size * K), or a proof that short-lag recycled transfers cannot persist on extremizers.
