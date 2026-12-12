# Shared incidence rank and robust diameter-slot matching

2026-12-12 UTC, w57 generation 3. Conditional written consequences of the established cut-rank obstructions, not a proof of the unrestricted root.

## Two-family pivot optimization

In MIXED-STABLE-COARSE-MOMENTS, suppose there are exactly two stable families. On the ground set M of nonaxial original diameter chords crossing both families, form the two band multigraphs G1,G2; each chord is an edge in each multigraph, with its original identity retained. Let R_i(X) denote the graphic-matroid rank of the edge subset X in G_i: number of vertices minus components, counting isolated vertices. The coarse equation cost for a set X of chords assigned to family 1 (pivot in family 2) and the rest to family 2 is exactly R1(X)+R2(M\X). Single-family chords require no coarse equation.

By the standard finite matroid intersection min-max theorem, the optimal cost is

    h* = min_{X subset M} (R1(X)+R2(M\X))
       = max{|I| : I subset M is a forest in G1 AND a forest in G2}.

Parallel pairs count as cycles in each multigraph. Thus one can optimize the pivot independently of the analytic residual calculation using ordinary graphic matroid intersection. It may improve strictly on either uniform pivot; the count of mixed diameter pairs is not the relevant invariant. Example with six abstract chord labels: in G1 the first three are all parallel and the last three form a path on three new edges; in G2 the first three form a path and the last three are all parallel. Each full graphic rank is 4, but the optimal sum is 2, and a maximum common forest has exactly two edges. These are abstract band incidences, not asserted realizable by an actual optimizer. No new geometric hypotheses are silently assumed.

The mixed-family theorem now gives r <= k+|A|+h*-1 under its explicit analytic and stability hypotheses. The unresolved objective is to bound this simultaneous forest number in actual antitone diameter band graphs or extract enough cuts to violate the inequality.

## Robust capacitated incidence matching (independent of nested families)

For any qualifying pure-cut collection in OBLIQUE-STRESS-RESIDUAL, choose positive oblique weights once for the full collection, and compute the full weighted chord residual R_e. Give a diameter chord one slot when R_e<1 and two slots otherwise. Connect each cut to every slot of each original diameter chord crossing it.

For every nonempty cut subset S, keep the same weights and recompute the residual with only S terms. The new minimum of a nonnegative sum is at most the old minimum (test the old minimizing scalar; for a zero longitudinal row the same conclusion is direct). Thus a previously good chord is still good. Apply the weighted cut-rank theorem to S with one transverse equation per remaining bad chord. Writing N(S) for the neighboring original chords and b(S) for the number of these bad in the FULL collection gives

    |S|+1 <= |N(S)|+b(S).

This holds for every nonempty S; all slots on N(S) are neighbors in the bipartite slot graph. Hall's theorem therefore gives an injection of cuts into adjacent diameter slots, even after removing ANY single slot anywhere in the graph. In particular if |S|=|N(S)|+b(S)-1, then for each slot of N(S) there is a matching of all cuts of S leaving that exact slot unused (apply Hall on S with the slot removed). This is stronger information than just a full-family count and can be used in searches for localized incidence defects. It gives no contradiction without actual geometry: many abstract slot graphs meet the strict Hall conditions.

Similarly, in the direction-free version, for every nonempty S the prior terminal rank bound implies |S|+1 <=2(|V(S)|-c(S)); this can be checked on connected chord components without summing per-angle budgets. This note proves only combinatorial consequences; it does not establish any missing geometric extraction or eliminate off-core original nonunit edges.
