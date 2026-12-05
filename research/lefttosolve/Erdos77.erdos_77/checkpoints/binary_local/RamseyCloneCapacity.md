# Capacity of a one-step twin lift

Start with an arbitrary red/blue graph, duplicate each vertex of a set $D$ once, and preserve every edge color between different original vertices. Partition $D$ into $D_R,D_B$ according to the color of the edge between each duplicated pair. If $C$ is an original red clique, its largest red lift has order $|C|+|C\cap D_R|$. Every lifted red clique projects to an original red clique, so maximizing this expression gives the exact red clique number. The same formula holds for blue. The kernel proof is `Erdos77CloneBarrier.clone_cap_iff_weighted` in `RamseyCloneWeights.lean`.

Suppose an old red cap is $r$, and every red edge lies in a red clique of order $r$. Raising the red cap by at most one forces $D_R$ to be a blue clique: two joined red vertices in $D_R$ would lift their common maximum red clique to order $r+2$. Conversely, if $D_R$ is a blue clique, every old red clique meets it in at most one vertex. This gives an exact characterization for both colors when both saturation hypotheses hold. If the two red/blue caps are $r,b$, the resulting gain is at most $r+b$. The exact maximum equals the largest order of a union of one red and one blue clique, since any shared vertex may be assigned to just one of the two clone classes.

More generally, take vertex covers $Q_R,Q_B$ of the red and blue edges which lie outside every old maximum clique of their color. Removing $Q_R$ from $D_R$ leaves a blue clique, and removing $Q_B$ from $D_B$ leaves a red clique. Hence the gain is at most $r+b+|Q_R|+|Q_B|$. The four statements in `RamseyCloneCapacity.lean` have independent axiom audits.

The deterministic calculation enumerates all old cliques and derives their exact forbidden subsets. It then computes the best disjoint choices for $D_R,D_B$ by dynamic programming on subsets. Reproduce with `python clone_capacity.py`. Vertex indices and the complete red edge list for each graph appear in `clone_capacity.json`.

| Old graph | Old caps | Maximum cliques in each color | Maximum vertices duplicated | New order |
| --- | --- | --- | --- | --- |
| Red quadratic residues modulo 5 | 2, 2 | 5, 5 | 4 | 9 |
| Red quadratic residues modulo 17 | 3, 3 | 68, 68 | 6 | 23 |
| Seed 77018, graph 0 on 10 vertices | 4, 4 | 1, 6 | 10 | 20 |

All red and blue edges in the two modular examples lie in maximum cliques of their color. The third graph has 12 red and 6 blue edges outside every maximum clique of their own color. Its optimum exceeds the sum of the old caps. Clique sizes and the table are finite computations. These conclusions concern a restricted extension scheme. They give no bound on optimal extensions with independently chosen edges from the new vertices and no convergence statement for the Ramsey limit.
