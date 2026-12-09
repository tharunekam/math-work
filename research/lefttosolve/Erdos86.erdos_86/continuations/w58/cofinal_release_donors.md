# Rare transverse donors at cofinally edge-maximal density

Written mathematics and exact finite replay, not a kernel certificate and not a proof of CofinalSparseWitnesses.

## A matching cover for all free edges

For a square-free graph on a coordinate cube F, let A be any set of missing edges each individually addable (free) in F. Write d=M_dim(F)-e(F), where M_k is the unrestricted edge maximum in Q_k. Then A has a vertex cover of size at most 2d.

Proof: choose a maximum matching N in A. For each direction, partition its matching edges by the parity of their endpoint with own bit zero, and keep the larger class. The resulting submatching N' has at least |N|/2 edges. It has no adjacent pair of edges, and two opposite edges of any square have different classes in their own direction, so N' contains at most one side of any square. Since every edge of N' was free alone, adding all of N' preserves square-freeness. Consequently |N|<=2d. The graph A is bipartite, so Konig's theorem gives a vertex cover of size |N|. The factor two is sharp for this assertion: two opposite retained edges of Q2 leave two individually free opposite edges, a matching of size two, with unrestricted deficit one.

This works for every subset of free edges; it is distinct from the n-color augmentation of arbitrary free edge sets in free_edge_augmentation.md. It controls vertex support rather than the number of free edges.

## Exact donor cover theorem

Let H be any square-free subgraph of Q_n, n>=2, with m edges. For a missing edge h call a square containing h a witness when the other three sides are retained. Let T be the missing edges with exactly one witness. For h in T its two transverse retained sides are called donors, and its parallel retained side is the middle edge. Put E=n*2^(n-1), P_k=M_k/(k*2^(k-1)), p=m/E, and a=(n-1)(P_(n-1)-p)>=0.

**Theorem.** There exists a set D of retained edges such that every h in T has at least one donor in D, and

    |D| <= 2[2n M_(n-1)-(n-1)m] = 2 a E.             (1)

For each axis j and each bit b freeze j=b. The missing edges whose unique witness uses transverse j and which lie in this facet are individually free in that facet: all their other possible witnesses were absent, and the sole witness has been removed. Apply the matching cover lemma to this release graph in the facet. Every endpoint of every release edge is incident to a retained j-edge, because its sole witness uses both these rungs. A minimum vertex cover may be chosen entirely among such endpoints. Lift each of its vertices to the incident retained j-edge, and take the union over j,b. This covers every unique-witness vacancy by an actual transverse donor, not a middle edge or an arbitrary retained edge. Its cardinality is at most twice the sum of the 2n facet deficits. Every retained edge belongs to exactly n-1 coordinate facets, giving (1). No maximum, saturation or lexicographic vacancy optimality assumption was used.

More generally let S be any set of s frozen directions, 1<=s<n. In each S-facet select any missing edges with nonempty witness-axis set wholly in S. All become individually free. Choose the same matching vertex covers and lift each cover vertex to *all* its retained incident S-edges. The resulting D_S meets the donor pair of **every original witness** of every selected missing edge, with

    |D_S| <= 2s [2^s M_(n-s) - e_(outside S)(H)].       (2)

This bound counts the actual retained donor edges, allowing coincident lifted edges from different facets. It is useful with the uniform absolute facet deficits in cofinal_facet_stability.md. It does not assert that arbitrary missing edges with many witnesses are free after freezing S.

## Cofinal consequence and an exchange-stability refinement

For any sequence of ordinary exact maximizers, the nonincreasing P_n converge. There are unbounded n with a_n=(n-1)(P_(n-1)-P_n)->0 (otherwise the harmonic sum of consecutive differences diverges). At every such n all uniquely witnessed missing edges are supported by transverse donors in a set of o(E) retained edges. This is a cofinal statement for **every** exact maximum at these dimensions, not for arbitrary relatively near-optimal graphs. It also holds whenever the absolute gap (n-1)(P_(n-1)-p(H)) tends to zero.

For an integer K>=1 define the transverse release load r_e to be the number of h in T having e as a donor. Assign each h to one donor in D. The number assigned to donors of load at most K is at most K|D|<=2KaE. Therefore the density of unique-witness vacancies whose two donors both have load <=K is at most 2Ka, uniformly even when K grows with Ka->0. This distinguishes concentration of the *incidence mass* from mere rarity of a donor set.

If H additionally admits no one-deletion/two-addition improvement (in particular for every ordinary maximum), use the structural result of single_witness_exchanges.md. A retained edge with at least two releases has all releases transverse, meeting one endpoint, and pairwise conflicting. Each unordered release pair forces a retained antipodal six-rim in its three-face. There is at most one rim per three-face and at most two such pairs per rim (one per omitted root). If C counts the three-faces containing these rims, then 2C >= sum_e binom(r_e,2), since transverse releases form a subset of the releases counted there.

Write t=|T|, and assign the t vacancies to D as above, with assigned counts k_e<=r_e and sum k_e=t. For |D|>0, Cauchy and the collision bound give

    4 |D| C >= t^2 - |D| t,
    8 a E C >= t^2 - 2 a E t.                          (3)

For |D|=0, t=0 and both inequalities hold directly. In particular if t/E>=c>0 on a cofinal absolute-gap sequence with exchange stability, then C/E >= c^2/(8a)-t/(4E) tends to infinity. If a=0 then t=0. This is stronger than the fixed linear collision lower bound based only on total t. However C/E can itself grow quadratically in n; the estimate does not guarantee a positive fraction of all three-faces. It also does not show that t/E tends to zero, let alone that vacancies are scarce: detour-rich missing edges are not controlled. The unrestricted root remains open.

## Finite replay

The exact integer checker constructs literal edge slots, geometric squares, and all antipodal six-rims. It exhausts the square-free Q2 and Q3 censuses, all eight Q4 maxima by a complete two-facet construction, and deterministic Q4/Q5 greedy graphs and their single-edge deletions, plus the named 55-edge Q5 witness, 56-edge seed and 54-edge exchange-stable witness. It checks maximum matching and equal-size vertex cover certificates, literal validity of the selected simultaneous augmentations, exact facet deficits, every assigned donor, literal one-deletion/two-addition stability among released edges, the six-rim inequalities, and the two-frozen-axis form of (2). Results: {"schema":1,"graphs":{"2":15,"3":2902,"4":208,"5":203},"facet_sets":90268,"matching_cover_checks":90268,"literal_augmentations":90268,"unique_witnesses":7299,"donor_covers":3328,"assigned_donor_checks":7299,"stable_graphs":1976,"rim_bounds":1976,"zero_deficit_facets":28656,"maxima":{"2":4,"3":8,"4":8,"5":1},"multi_axis_families":11984,"sharp_factor_example":true}. Q4/Q5 samples beyond the explicitly complete Q4 maximum census are not exhaustive. The analytic cofinal statement is not a finite-computation conclusion. No 683-edge witness or unrestricted root verification.
