# A local characterization of saturated signed cube graphs

Use the fully frustrated signing of short_negative_cycles.md, in which every host square has negative sign product. A square-free subgraph is saturated if adding any single missing host edge produces a full square. For a missing edge e let D(e) count the coordinate directions in which the three other sides of a square through e are all retained. Saturation means D(e)≥1 for every missing edge.

**Exact characterization.** For a saturated square-free graph H in any dimension, the following are equivalent.

1. Every retained cycle has positive sign product.
2. There is no retained negative cycle of length at most 12 supported on at most six directions.
3. Every coordinate square contains an odd number of retained edges.
4. H is exactly the positive edge set of a vertex switching of the fully frustrated signing.

For every missing edge choose one retained detour through the other three edges of an incident square. Its sign product is minus the sign of the missing edge. In any host square with q retained edges, replace the 4−q missing sides by their detours. The resulting retained closed walk has sign (−1)^{1+4−q}, length 12−2q, and uses at most 2+(4−q) axes. If q is even, this is a negative closed walk, so it contains a negative simple cycle of no greater length in the same face. In particular, a two-edge square gives a cycle of length at most eight in at most four directions. This proves 2⇒3. If 3 holds, assigning positive signs to exactly H gives negative sign product on every square. The ratio to the original signing is positive on all square boundaries, hence on all closed walks, by commuting adjacent coordinate flips and cancelling equal consecutive flips. Integrating this ratio along paths from one root gives a vertex switching. This proves 3⇒4. The remaining implications are immediate.

Thus a saturated graph with no local obstruction from 2 has density at most 1/2+1/(2√n) by the signed adjacency bound. A persistent superhalf density among actual extremizers forces a retained negative cycle in some six-dimensional face, with a fixed length bound independent of the excess. A positive *fraction* of such small faces requires additional information about the available detours.

## A finite frequency dichotomy

Write v for the empty-square fraction and b_6 for the fraction of six-faces containing a retained negative cycle of length at most 12. For 0<η<1 write a_η for the fraction of all host edges which are missing and satisfy D(e)<ηn. Any square-free graph on Q_n with n≥6 satisfies
\[
 b_6\ \ge\ (v-4a_\eta)_+\,(\eta-3/n)_+^4 . \tag{1}
\]
Indeed, at most 4a_η of all squares contain a missing edge with fewer than ηn detours, by incidence counting. Sample an ordered two-face, with a uniform root, then four further distinct axes in order outside its base directions. In an empty face with four well-supported boundary edges, assign the four further axes to the edges in a fixed cyclic order. For each edge, neither base axis can give a detour. After the preceding choices at least ηn−3 of its detour directions remain, so the conditional probability of obtaining the desired detour is at least (η−3/n)_+. The resulting six-face is uniform. The four successful choices give the negative walk above, proving (1).

The same proof with two further axes gives b_4≥(f_2−4a_η)_+ (η−1/n)_+², where f_2 is the fraction of squares containing exactly two retained edges, and b_4 detects negative cycles of length at most eight in four-faces.

For density p≥1/2+ε, the signed-square degree identity gives v≥(4nε²−1)/(n−1). Thus along any superhalf sequence with b_6→0, for every fixed η>0 at least ε²−o(1) of all edges are missing with D(e)<ηn. In saturated graphs all these edges have at least one detour. The conclusion permits the detour counts to diverge sublinearly.

A purely existential six-face certificate and its frequency in a random face have different quantifiers here. The obstruction in 2 exists in every sufficiently high-dimensional saturated superhalf graph. Equation (1) locates the separate mechanism that can prevent a positive six-face frequency.

The shared replay in short_negative_cycles.js tested the detour walks across all 2,902 square-free Q3 masks. Among 74 saturated graphs, exactly 32 were balanced. In the 113-edge acyclic Q6 witness, 112 of 121 even-occupancy squares had all required detours. That witness itself is unsaturated.
