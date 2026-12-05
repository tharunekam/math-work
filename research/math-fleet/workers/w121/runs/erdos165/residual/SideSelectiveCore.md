# Side-selective Hall cores and tight-component contraction

Generation 16; continuation of MinimalSignedCore.md and RobustCoreCover.md. This is a finite auxiliary theorem, not a solution of the Ramsey root.

Let U be an independent outside set with signed blocker set C=A∪B of cardinality |U|−1. For each unsplit blocker c∈A use its nonempty trace T_c=N(c)∩U. For each mixed split blocker c∈B use its two nonempty disjoint sign traces T_c^0,T_c^1. Call these the permitted sides of c (a single side in the unsplit case).

**Exact side-selection characterization.** U is an inclusion-minimal deficient set if and only if for every nonempty J⊆C and every choice of one permitted side L_c for each c∈J,

    |union_{c∈J} L_c| ≥ |J|+1.                    (1)

Proof, necessity: deleting the union T disables each c∈J, not just those whose ENTIRE old neighborhood was removed. Unsplitting needs its only trace; mixing needs both sides. Since T is nonempty, U−T is a proper subset. All its blockers belong to C−J by monotonicity. Minimality therefore gives |U|−|T| ≤ |C|−|J| = |U|−1−|J|. Rearrange.

Sufficiency: for a proper subset V⊊U, take J=C−C(V). If J is empty, |C(V)|=|U|−1≥|V|. Otherwise each disabled blocker has at least one permitted side disjoint from V. Choose such a side for each c∈J. Their union lies in U−V; by (1), |U−V|≥|J|+1. Hence |C(V)|=|U|−1−|J|≥|V|. Since U itself is deficient, it is minimal. No graph-theoretic independence condition is used other than the old signed profile allowing this U and its subsets.

Equivalently, for every root u∈U and every simultaneous choice of one side for each blocker, there is a bijection from C to U−{u} respecting the chosen sides. This is Hall's theorem, since deleting the root reduces the support union by at most one. Conversely a violation of (1) has a nonempty union T of size at most |J|; choose a root inside T and Hall fails. By the connected-support selection lemma of generation 15, selecting one permitted side per blocker also admits a rainbow spanning tree using edges WITHIN those chosen sides. This strengthens the earlier opposite-sign tree statement: any of the 2^|B| simultaneous side choices works, not just the full mixed trace graph.

## Tight unsplit components

Form the hypergraph on U consisting of the unsplit traces, and take its connected components (including isolated vertices). Write components U_i and the associated unsplit blocker sets A_i. Suppose each component satisfies |A_i|=|U_i|−1, and its internal nonempty blocker subfamilies satisfy strict Hall expansion. In that case the number of components is |B|+1, by |A|+|B|=|U|−1.

For each mixed blocker replace each of its two sides by the set of component indices it meets. Then (1), and hence minimal deficiency, holds exactly when these contracted sides have strict Hall expansion for EVERY nonempty subfamily of mixed blockers and EVERY choice of one side per such blocker.

Necessity: for a chosen mixed subfamily J_B, let I be the components met by its chosen sides. Add all unsplit blockers in these components to the subfamily. The union is contained in union_{i∈I} U_i. Its required cardinality is at least |J_B|+sum_{i∈I}|A_i|+1. Substituting tightness yields |I|≥|J_B|+1.

Sufficiency: for arbitrary chosen J=J_A∪J_B, consider the components touched by chosen mixed sides or selected unsplit traces. In each such component the union has size at least |J_A∩A_i|+1: this is the assumed internal Hall condition if there are selected unsplit traces, and nonemptiness otherwise. If J_B is nonempty, at least |J_B|+1 components are touched by contracted expansion. If J_B is empty and J is nonempty, at least one is touched. Summing gives (1).

In particular each sign side of every mixed blocker must meet at least two components; and after omitting any one component every side selection has a matching of mixed blockers onto the remaining |B| components. This yields a strictly sharper test than expansion of the full old mixed traces.

## Strict example and certificate implication

Let U={0,1,2,3}, with two unsplit traces {0,1}, {2,3}, and one mixed trace with sign sides {0,1}, {2,3}. The complete incidence graph (no edges within either part) is triangle-free, with all blocker traces persistent under single deletion, every outside vertex adjacent to an unsplit blocker, and full trace supports satisfying strict Hall expansion. Nonetheless U is not a minimal core: {0,1} alone is deficient. The side-selection test rejects it by choosing the first unsplit trace and the first mixed side, whose union has size 2 rather than 3. The two unsplit components are tight; the contracted mixed side is a singleton and fails the criterion. To realize U against a maximum reference set S in an actual signed split, add a fourth reference vertex adjacent to all four U vertices, split it and assign a constant sign. The original bipartite graph then has a perfect matching (choose one vertex in each unsplit pair for their unsplit blockers, and the remaining two for the two split blockers), so alpha=4. Its fourth blocker remains inactive. This gives a concrete strictness example satisfying the original reference maximum condition.

Generation-15 robust-core cover may now discard precisely the restricted sign assignments failing (1), rather than only testing trace counts and full support expansion. This is an exact per-U minimal-core count; summing still gives only a union bound for unsafe signings. No asymptotic estimate showing that sum below one in a deletion-critical counterexample is known here. The tight-component reduction is exact only under its stated tightness and internal expansion hypotheses; no claim that arbitrary extremal cores satisfy those hypotheses.

The companion Lean module proves the side-cover inequality and its abstract converse using the already defined minimal-failure and graph blocker operators. The rainbow matching, tight-component contraction and probability consequences above are mathematical proofs; the latter are not claimed kernel-formalized. Finite audits independently compare direct proper-subset failure with enumerated permitted-side unions, and the contracted test where applicable.
