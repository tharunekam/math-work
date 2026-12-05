# Exact star optima with positive limiting vacancy

For even `a,b≥4`, there is a square-free graph on `Q_n`, `n=a+b`, with degree `n/2+1` everywhere and empty-square proportion

\[
 v=\frac{b(a-4)}{4\binom{n}{2}}.
\]

At **every** vertex its incident edges are the unique cardinality maximizer among all square-free replacements of that star. Consequently no nondecreasing sequence of single-star moves can leave this graph. Every full coordinate direction also maximizes cardinality with the other directions fixed. Taking `a=b→∞` gives edge density `1/2+1/n` and vacancy tending to `1/8`.

## Base rows and one additional perfect matching

Partition the coordinates into blocks `A,B` of sizes `a,b`, and partition each block into disjoint pairs. In each pair give the two coordinates opposite constants `c_i∈{0,1}`. For a block `G`, let `z_P` be the parity of the bits in pair `P` and set, over the two-element field,

\[
 q_G(x)=\sum_{P<Q}z_P z_Q+\sum_{i\in G} c_i x_i.
\]

The derivatives of `q_G` within a pair are complementary and are independent of both bits of that pair. Flipping either coordinate of another pair reverses both derivatives. Use base rows `f_i=∂_i q_A` in `A` and `f_j=∂_j q_B+q_A` in `B`, so exactly one direction of each pair is present at every vertex. Within one pair a face has two opposite retained edges. Between distinct pairs in one block a face has two adjacent retained edges. Across blocks the two parallel `i∈A` edges have the same value. If it is one, exactly one of the `j∈B` edges is present, since `∂_i f_j=f_i`. If it is zero, the two `j` edges agree. Both row values are fair, and the `B` row is fair conditional on the `A` bits because `b≥4`. Each cross pair therefore has vacant-face proportion `1/4`.

Fix two `A` pairs `P₀,P₁`. At `x`, put `s=q_A(x)+parity(x_B)` over the two-element field and select the unique base-missing direction in `P_s`. Add that edge. The selector `s` stays fixed along the added edge, as do the two derivative values of its pair. Hence the additions form a perfect matching. Within different pairs of one block the two holes are adjacent and cannot both be added. Within one `A` pair the two parallel holes are separated by a present base direction of that pair. Flipping this other direction reverses `q_A`, so at most one of the parallel holes is added. Across blocks flipping a `B` coordinate switches the selected `A` pair, again preventing both parallel additions. The graph remains square-free.

Each added `A` edge covers exactly `b/2` original empty squares, one per base-missing `B` direction at its endpoints. These directions agree at both ends since `∂_i q_A=0` on the added edge. No originally empty square contains two additions. Subtracting `2^(n−1)b/2` covered vacancies from `2^(n−2)ab/4` gives the stated proportion.

## Exact local optimality

Freeze a star. Two candidate axes conflict if their two opposite sides in their common square are both present. Already in the base graph, the base-missing `A` axes form a clique in this conflict graph: at most one direction per pair is missing, and every other pair flips its two row values. The same holds for the base-missing `B` axes. Every base-present `A` axis conflicts with every base-missing `B` axis by the cross-block derivative rule. Further additions only enlarge the conflict graph.

A feasible star that includes a base-missing `B` axis contains no base-present `A` axis. Its size is at most `b/2+2`, strictly below `n/2+1` since `a≥4`. Every other feasible star contains at most the `n/2` base-present axes plus one base-missing `A` axis. The construction attains that maximum. Any equal-size replacement preserves the base graph at every edge and uses the same number of additions. Each additional `A` edge can cover at most `b/2` of the original vacancies. The constructed matching attains that bound without overlap. Thus even a tie for star cardinality cannot reduce vacancy. In fact a nontrivial tie is impossible. The replacement preserves the base graph, so the bound `n/2+1` applies at every vertex after the move. Each other endpoint of a newly added edge already had degree `n/2+1` and has only one edge in the changed star. An addition would exceed its degree cap.

For a full direction `i`, its sites are the edges with lower endpoint `x_i=0`. Connect two sites across `k≠i` when both parallel `k` edges are present. The selected `i` sites form an independent set. An injection from absent sites to adjacent selected sites defines a matching covering all absent sites, which proves maximum cardinality.

For missing `i∈A` at lower endpoint `x`, the newly selected matching direction `k` at `x` must come from a different pair: in the same pair the missing direction would be `i` itself. The `k` edge at `x` is added, and its parallel edge at `x⊕e_i` was base-present. Toggling `k` also makes `i` base-present. Send the missing site to the one at `x⊕e_k`. This is injective because the added edge is a matching and both lower endpoints have bit `i` zero. For `i∈B`, let `k` be the base-present direction in any fixed `A` pair at `x`. Its two parallel edges are both present, toggling `k` changes the `B` row via `∂_k q_A=1`, and the choice of `k` is unchanged along this edge. This gives a perfect pairing of missing and retained sites in that direction.

Only the four directions of `P₀,P₁` have density `3/4`. All other directions have density `1/2`. Replacing a half-density row by the parity of its partner bits retains its cardinality and covers every face meeting that row. When `a>4`, some such full-axis ties reduce vacancy. The star tie-break and the whole-axis cardinality tests alone therefore allow positive limiting vacancy.

`paired_star_obstruction.py` checks the actual cube edges and faces, injectivity of all axis witnesses, and every one of 17,891,328 star replacement patterns over the three smaller test cubes. The recorded instances are in `paired_star_obstruction.json`.
