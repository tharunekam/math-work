# Limits of matching allocations for the paired-star example

In the base graph of `paired_star_obstruction.md`, no square-free supergraph can add a base-missing `B` edge. At each endpoint every such choice conflicts with every base-present `A` direction. Thus any choice of the added perfect matching leaves all `B` rows at density one half. Original vacancies are cross faces, so whenever vacancies remain there is a whole-axis, cardinality-preserving parity replacement that reduces them.

Rotating the paired construction in slices with separate selector coordinates does not help if each selector row flips across each core direction. Then a square between a selector and a core coordinate has exactly one selector edge, regardless of the core row. Within a slice where core row `i` has density one half and an incident vacancy, restrict the parity replacement to that slice. This preserves the global edge count, leaves the selector faces covered and square-free, and covers every internal face meeting `i` in the chosen slice. An aggregate direction can have density above half and still admit this move.

## A no-go theorem for coupled two-block selectors

Keep the paired quadratic slopes `u_i=∂_i q_A` and `v_j=∂_j q_B`. Allow arbitrary functions `P` on the `B` cube and `Q` on the `A` cube, with rows

\[
 f_i(x,y)=u_i(x)\mathbin\oplus P(y),\qquad f_j(x,y)=v_j(y)\mathbin\oplus Q(x).
\]

If the base is square-free and has a vacant face, and both selectors vary, there is no perfect matching of individually addable edges. In particular one cannot preserve this base, add precisely one edge incident to every vertex, and spread the resulting premium across both blocks. The assertion concerns this two-block selector model.

For a type `t∈{0,1}`, the `A`-edges with `u_i=t` form an `a/2`-regular graph, since the two axes in each pair have opposite slopes at every vertex. Define `W_A(t,q)` as the number of type-`t` edges whose two endpoints have `Q=q`. Counting incidences of each color in this regular graph yields

\[
 W_A(t,0)-W_A(t,1)=(a/4)(|Q^{-1}(0)|-|Q^{-1}(1)|),
\]

independent of `t`. Define `W_B(s,p)` symmetrically. Each cross face is a product of one `A`-edge and one `B`-edge. Hence square-freeness requires `W_A(1−p,q)W_B(1−q,p)=0` for all `p,q`. Vacancy requires `W_A(p,q)W_B(q,p)>0` for at least one `p,q`. Faces inside one block always have two edges.

If both selectors are balanced, the positive types of `W_A(t,q)` are independent of `q`, and likewise in `B`. The positive types from a vacancy would then give a full face at the complementary selector values. Thus some selector is biased. Swap blocks if necessary. Complementing `Q` and all `v_j` together leaves all rows unchanged and preserves the paired derivative form by replacing `q_B` with `q_B⊕parity(B)`. We can assume `Q=0` is the majority color. Both types satisfy `W_A(t,0)>0`, hence `W_B(1,p)=0` for both `p`. The `B` regularity identity makes `P` balanced. Positive vacancy implies `W_B(0,p)>0` for both colors, forcing `W_A(t,1)=0` for both types. Thus the minority `U={Q=1}` is independent in the full `A` cube and `P` changes across every type-one `B` edge.

The type-one `B` graph has two connected components, distinguished by `q_B⊕parity(B)`. To verify connectivity, write `z_G` for the parity of the two coordinates of pair `G` and `t_G` for its bit with `c=1`. The allowed move in pair `G` toggles `z_G`; it toggles `t_G` precisely when `1+Σ_{H≠G}z_H=1` in the two-element field. The commutator of the moves in two distinct pairs leaves every `z` fixed and toggles the two corresponding `t` bits. Those changes generate all even changes of `t`. The pair moves reach every `z`, and for fixed `z` the invariant specifies exactly the parity of `t`. This proves the component statement, also for a single pair when there are no commutators. Since `P` and `parity(B)` both flip at every type-one edge, their difference is constant on each of the two components. Thus, up to a constant, `P` is either `parity(B)` or `q_B`. The parity choice has no monochromatic edges and cannot have vacancies. We conclude `∂_j P=v_j`.

Consider `x∈N(U)`, so `Q(x)=0`. Let `K(x)` be the nonempty set of `A` directions whose neighbor lies in `U`. A base-missing `A` edge outside `K(x)` is blocked by every base-present `B` direction, since `f_j=v_j=1` there and `∂_j P=1`. A base-missing `B` edge is blocked by each base-present `A` direction in `K(x)`, since `v_j=0` and `Q` changes on that `A` edge.

If all slopes `u_i(x)` for `i∈K(x)` agree, choose a `B` phase `p` making all those `A` directions present. Such a phase exists since `P` is balanced. No absent edge at that full vertex is individually addable. Otherwise, for every `B` phase some present `A` direction belongs to `K(x)`. Thus a perfect matching through the vertices over `N(U)` must use `A` edges from `N(U)` into `U` at each fixed `B` state. It would require `|N(U)|≤|U|`. Regularity gives the opposite inequality. Equality would force every neighbor of `N(U)` to lie in `U`, making the disjoint union `U∪N(U)` closed under adjacency. Connectedness then gives equal-sized partite color classes of the entire cube, contrary to `U` being a nonempty strict minority.

If the biased selector is constant, the argument at the start applies (with blocks exchanged if necessary): only one block can receive additions. The theorem does not assert impossibility for two partial matchings with different local degrees.
