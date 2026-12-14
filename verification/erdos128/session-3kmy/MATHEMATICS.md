# Fin10 donor and selected Vega16 support transport

**Mathematical handoff — session `sess-20261214-0602-3kmy`.** Source checkpoint: `411383407e561f496c539e034d7542f10d30d556`, tree `a0b90431c2d1374cdb21fc1510a58064c754904c`. This records the proof architecture and its remaining verification obligations. It does not claim a completed Fin10 donor, registered H2 result, or Erdős 128 root theorem. Original certificate, geometry and rounding contributions remain credited in their source files.

## 1. The ten-vertex problem

The fixed graph is `W160TenMeaning.rel` on `Fin 10`, with neighbor masks `[896,832,672,592,392,324,170,85,51,15]`. The intended donor takes nonnegative weights `w`, total mass one, and the hypothesis that every independent set has weight at most `2/5`. It returns `t` with

\[
0\le t_x\le w_x,\qquad \sum_x t_x=\tfrac12,\qquad
\sum_x\sum_y\mathbf1_{x\sim y}t_xt_y\le\tfrac1{25}.
\]

The energy counts both orientations of every undirected edge. These constants and the literal graph are preserved in [SupportContracts3kmy](../../../lemmas/E128Session3kmy/Support/SupportContracts3kmy.lean).

[ArchivedMesh](../../../lemmas/E128Session3kmy/Geometry/ArchivedMesh.lean) stores 24 homogeneous rows: ten coordinate rows and fourteen independent-set rows. Each latter row has coefficient `−3` on its independent set and `2` elsewhere. At mass one its nonnegativity is exactly

\[
2\sum_xw_x-5\sum_{x\in I}w_x=2-5w(I)\ge0.
\]

Thus the independent-set hypothesis implies membership in this closed, mass-one polytope. `OriginalSparseMesh.graph_rows` checks the row classifications and independence; `graph_good` makes the implication over real weights. The argument uses the actual `2/5` threshold. [Source](../../../lemmas/E128Session3kmy/Geometry/OriginalSparseMesh.lean)

## 2. From the cone to 1,006 archived simplices

The geometry works first in the homogeneous cone defined by those rows. At an internal node, `FaceFan.ray` chooses the minimum ratio of a point's facet value to a positive apex facet value. Subtracting that multiple of the apex preserves all inequalities and reaches a facet. Checked nonnegative row decompositions and integer span identities justify descent to a child; recursion expresses the point as a nonnegative combination of listed vertices. `topSpan` supplies the full top-level span hypothesis. These lemmas prove coverage for every feasible point. [Ray and branch lemmas](../../../lemmas/E128Session3kmy/Geometry/FaceFan.lean)

There are 78 stored integer vertices, each of mass 60. The generated fan has 885 output definitions and produces 1,006 ten-vertex rows. `linked` matches their labels to the original archived cells. `RouterFinal.finish` divides vertices by 60, transfers the cone coefficients to an archived family, and uses total mass one to make their sum one. This gives `Covers`, an actual barycentric representation. Repeated generators can be combined in one coefficient; their order is irrelevant. [RouterFinal](../../../lemmas/E128Session3kmy/Geometry/RouterFinal.lean), [ConeCovers](../../../lemmas/E128Session3kmy/Geometry/ConeCovers.lean)

## 3. The 991 ordinary certificates and fifteen exceptional cells

`Good (packet k)` means that **every real barycentric point** in cell `k` has a dominated half of energy at most `1/25`. The packet encoding uses denominator `15360 = 256·60`; a bank half has mass `7680`. For terminal certificates, positive integer policy weights verify pairwise cross-cost bounds

\[
25\sum_p n_p\,\mathrm{cross}(k_{pi},k_{pj})
\le15360^2\sum_p n_p.
\]

`TenMeaning.decoded_leaf` and `Interpolation.simplex_half` turn these finite inequalities into the real-valued conclusion; `TenCover.terminal` packages it as `Good`. `TenCover.glue` combines midpoint children through exact integer midpoint identities and `midpoint_covers`. Deferred transfers use checked affine-coordinate identities and nonnegative coefficient mixtures at the actual point; they do not assume every affine row is nonnegative. [TenMeaning](../../../lemmas/E128Session3kmy/Geometry/TenMeaning.lean), [TenCover](../../../lemmas/E128Session3kmy/Geometry/TenCover.lean), [TenSigned](../../../lemmas/E128Session3kmy/Geometry/TenSigned.lean)

The exceptional labels are `204,205,281,289,313,332,516,531,542,547,604,642,644,648,685`. `MeshFifteen` supplies twelve integer normal vectors and a witness for every ordered pair of exceptional cells. Under the involution `[1,0,3,2,5,4,7,6,8,9]`, each transformed source vertex has nonpositive witness value, at least one strictly negative; every vertex of the proposed exceptional donor has nonnegative value. Consequently a strictly positive source barycentric combination cannot lie in any exceptional donor cell. [MeshFifteen](../../../lemmas/E128Session3kmy/Exceptional/MeshFifteen.lean)

`FifteenAssembly` identifies these tables with the archived vertices, verifies the graph automorphism, mass and row inequalities, and invokes `heavy_mesh` on a transformed point. Its covering cell must therefore be ordinary. The selected ordinary cell may depend on the point. For zero barycentric coefficients, `CoversUnion` uses closedness: each simplex cover is a continuous image of the compact standard simplex, and the finite ordinary union is closed. Moving the coefficient vector toward the positive barycenter gives interior points in this union; their limit belongs to it too. `TenSigned.transfer_at` then pulls the ordinary half back through the inverse graph permutation, preserving domination, mass and energy. [FifteenAssembly](../../../lemmas/E128Session3kmy/Exceptional/FifteenAssembly.lean), [CoversUnion](../../../lemmas/E128Session3kmy/Exceptional/CoversUnion.lean)

The exact bridge is `good_of_991`: certificates for every `ordinary k` imply `Good` for all 1,006 cells. `sparse_of_991` then applies `OriginalSparseMesh.sparse_of_cells`. The generated `OriginalTenClass.ordinary_good` dispatches 42 blocks, omitting the fifteen exceptional cases, and `ten_class_sparse_half` removes the certificate premise. That final composition still needs the complete accepted verification result. [Frozen full request](full-harness/requests/full-repair4-local.json)

## 4. Correct direction of support transport and rounding

The 59 tables are selected support containers on `V = Fin 8 ⊕ Fin 8`, with maps **from Vega16 into Fin10**. They preserve edges when both endpoints have positive weight. Pushing weights forward sums each fiber. The preimage of a Fin10 independent set, restricted to positive weights, is independent in Vega16; the strict Vega16 bound `<2/5` therefore supplies the donor's weak bound `≤2/5`. No injectivity or ten-vertex support bound is assumed. [TenSupportHom](../../../lemmas/E128Session3kmy/Support/TenSupportHom.lean), [TenSupportTable](../../../lemmas/E128Session3kmy/Support/TenSupportTable.lean)

For a donor half `t`, `SupportLift.lift_half` sets

\[
u_i=w_i\frac{t_{f(i)}}{(f_*w)_{f(i)}},
\]

with ratio zero on a zero-mass fiber. It proves `0 ≤ u ≤ w` and `f_*u = t`. The energy direction is **source energy ≤ pushed target energy**: preserved source edges contribute to target edges, while additional target edges contribute nonnegative terms. This yields a Vega16 half with the same energy bound. [SupportLift](../../../lemmas/E128Session3kmy/Support/SupportLift.lean)

Rounding transfers mass from a partially filled vertex of higher weighted degree to one of lower weighted degree, until one empties or saturates its capacity. The quadratic energy does not increase, total mass stays fixed, and eventually at most one coordinate is partial. The result is exactly `choose w I j`: full capacities on `I`, residual `1/2 − w(I)` at `j ∉ I`, and zero elsewhere. **The output set `I` need not be independent.** [W160Mask](../../../lemmas/E128Session3kmy/Support/W160Mask.lean)

`Fin10Support3kmy` substitutes the completed donor into this construction. Its selected-container hypothesis, `0 < w i → active k i = true`, remains explicit. No theorem here establishes that hypothesis for every relevant Vega16 weight vector, so this endpoint alone does not close registered H2 or the root problem. [Endpoint](../../../lemmas/E128Session3kmy/Support/Fin10Support3kmy.lean)

## 5. Actual acceptance and remaining gates

Run `49248781783` accepted seven fresh modules with strict compilation, independent kernels and the seven-declaration standard-axiom audit: `MeshFifteen`, `CoversUnion`, `W160Mask`, `SupportLift`, `TenSupportHom`, `TenSupportTable`, and `RouterFinal`. Its 54 inherited dependencies retain their authenticated earlier successes. This accepts generic separation, closure, transport and rounding lemmas, including the conditional support theorem; it does not accept the complete donor. [Exact verdict](front/receipts/49248781783/selected-raw/verdict.json)

The original HeavyMesh compilation exceeded an RSS budget in run `49255883608`, with empty compiler streams and no declaration identified. The new same-statement proof splits `out883` into its six children, giving eleven chunk sizes `186,174,177,12,12,80,121,69,9,5,161`. Exact prefix boundaries are `0,186,360,537,549,561,641,762,831,840,845,1006`. An inductive `links_append` lemma combines the chunk proofs; symbolic `ofFn`/flatten/map identities establish their concatenation. Informational prints follow `topSpan` and each chunk. The finite-data check is not a Lean proof. [HeavyMesh](../../../lemmas/E128Session3kmy/Geometry/HeavyMesh.lean), [RSS verdict](heavy/receipts/49255883608/verdict.json)

Split probe `49259330738` also ended in a controlled RSS stop: its 9,287,237,632-byte budget was crossed at sampled RSS 9,299,890,176 bytes after 12.500760 seconds. RouterFinal compiled and passed its independent kernel check, but HeavyMesh produced no accepted object or captured progress text. The declaration location remains unknown. The next diagnostic isolates the imports and the exact source prefix through `topSpan`, with separate strict compile/kernel exits; those checks cannot replace the full HeavyMesh gate. [Separate split-run verdict](heavy/receipts/49259330738/verdict.json) Remaining gates include HeavyMesh compilation/kernel replay; `OriginalSparseMesh` and geometry contracts; complete ordinary/deferred-certificate assembly; `FifteenAssembly` and `OriginalTenClass`; then the actual donor-fed support endpoint and literal contracts. The parallel sixteen-worker retry uses source `a566…`; its receipts must not be relabeled as the new `4113834…` source. Full joining, all required axiom checks, and the exact registered theorem gates remain necessary.
