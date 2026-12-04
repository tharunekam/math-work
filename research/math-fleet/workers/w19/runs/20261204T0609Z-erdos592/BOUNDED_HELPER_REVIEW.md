# Independent review of the checked w19 helper milestone

## 1. Reviewed artifacts and verification boundary

The three source files below were independently read against their local checker receipts. Each source hash agrees with its receipt, each main module exited zero with empty stdout/stderr, and each accompanying axiom audit exited zero. The common pinned environment is Lean 4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

| Module | Reviewed source SHA256 |
| --- | --- |
| `W19BoundedPivot` | `1b1c88a8080b8210842aed96aee6fd721107293c94a39eff51e9ab40e567c975` |
| `W19NestedPivot` | `0bd40fd344e80d721fd7f0979b86f67e1d6121a337abe2e1ffe5d75f722b21c8` |
| `W19OrdinalCoreNarrow` | `d54ef242453070f3858df21e8a07e12b84149bd1e1ac8dcf5f6b74f869005d28` |

The receipts are in `lean-verifier/results/<module>/receipt.json`, with corresponding `<module>Audit` directories. The seven BoundedPivot declarations, two NestedPivot declarations, and nine CoreNarrow declarations report only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, or subsets of those. This review did not rerun the already successful compiler jobs.

These are exact helper checks. Their receipts explicitly set `official_root_check` to false. The registered `Erdos592.erdos_592.answer` and main theorem have not been completed by these modules. No checked declaration supplies the missing height-three joint realization or the full ordinal classification.

## 2. Exact meaning of the bounded nested pivot

`mass ds` is the sum of the strictly positive numbers `d+1`. Thus `cutPivot k ds` searches for the block containing the zero-based leaf rank k. Its output is the block index and the number of leaves in earlier blocks. `pivotBounds` is valid even for an out-of-range rank; it only bounds the returned coordinates. The stronger `cutPivotSpec` requires `k < mass ds` and locates an actual list entry with the required half-open interval inequalities.

The nested profile is a list of outer blocks, each itself a nonempty list of encoded positive inner-block sizes. `outerCounts` replaces an outer block by `mass ds - 1`, so that the one-level algorithm can be reused. The nonempty hypothesis in `outer_mass` and `outerCutSpec` is essential: an empty outer block would have mass zero, but the encoded count zero would be interpreted as one leaf. The proofs retain this hypothesis explicitly for every outer block.

For a valid rank, `outerCutSpec` obtains a decomposition `blocks = pre ++ ds :: tail`. Its two pivot coordinates are exactly `pre.length` and the total leaf mass of `pre`. The residual rank `k - mass(pre)` lies inside `ds`, so applying the one-level specification again is legitimate. `nestedPivotSpec` then obtains `ds = left ++ d :: right` and identifies all four returned coordinates:

| Coordinate | Exact value |
| --- | --- |
| Outer block index | `pre.length` |
| Leaves before the outer block | `(pre.map mass).sum` |
| Inner block index within that outer block | `left.length` |
| Leaves before the inner block in the whole profile | `(pre.map mass).sum + mass left` |

The final inequalities place k inside that inner block of size `d+1`. The list lookup in `nestedPivot` is therefore justified under the theorem's hypotheses; its default empty list is never used in that case. Each coordinate belongs to `Fin (k+1)`, so the statistic has at most `(k+1)^4` possible values for fixed k. The inner block index is local to the chosen outer block; it is not the total number of earlier inner blocks in the whole profile.

No issue was found in the statement or proof. The result is stronger than a bare finite-codomain assertion because it proves the actual nested location. It says nothing about how long the current block continues, the closing height to a later selected cut, or whether two decorations on one shared tree can be glued. Invalid ranks and empty outer blocks should not be given the exact-location interpretation merely because `nestedPivot` remains a total function on them.

Attribution is retained: the one-level pivot and its two foundational proofs are adapted from @aliuyar1234's accepted Erdős 591 proof at upstream commit `618a8ba165fb9d0097808c5bf546444d1790f289`, under Apache 2.0. The nested normalization and decomposition are the new w19 extension.

## 3. Exact canonical Ramsey interface

`W19OrdinalCoreNarrow` imports the actual `OrdinalCardinalRamsey` definition from `FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph`; it does not introduce a local substitute. That definition quantifies over complementary red and blue simple graphs on `α.ToType`, with a red clique of order type β or a blue clique of cardinality n. The registered Erdős 592 theorem uses this same constant at `α = β_target = ω ^ β` and `n = 3`.

The proof of `ordinalCardinalRamsey_nat_iff` correctly turns the blue graph into a clique-free graph and identifies red cliques with blue-independent sets through graph complementation. The finite-cardinality/finset conversion is exact, so it does not weaken a cardinal-n clique into an at-most-n condition. `ordinalCardinalRamsey_triangle_iff` is the direct specialization to the diagonal source/target and three vertices.

The remaining transport results have the required order hypotheses. An order embedding pulls a clique-free graph back, maps an independent subset to an independent image, and preserves that subset's ordinal type. Equality of carrier order types supplies an order isomorphism, not merely a cardinal bijection. `independent_in_subset` uses the subtype order and returns an actual subset of the original chosen set. No countability hypothesis is needed for these generic equivalences; countability is still required wherever the root Erdos592 theorem imposes it.

One important application constraint is explicit in `ordinalCardinalRamsey_nat_mono_source`: enlarging the source preserves a relation with the target β fixed. It does not infer the diagonal property at a larger ordinal, because that would also enlarge the red target. The carrier-equivalence theorem is the appropriate bridge when a concrete height-three tree has been proved to have the required exact order type.

No issue was found in these interfaces. They provide a sound target for a later tree/strategy construction, but the existence of the requisite independent set is an input to the transfer lemmas and remains the substantive mathematical obligation.

## 4. Independent review of the all-length flat adapter and separator

The frontier agent's mathematical note `research592/frontier/GLUING.md` (SHA256 `fa1c83e8954a577099657d4c0b2e1c1d1df0f158505f5f996d9dbdc69dcee9fe`) and constructor `research592/frontier/gluing.py` (SHA256 `5b349bddb31e3cbd83a46960479ccbda952dc3512e061ca24f4d307d7da0be31`) were read independently. The following conclusions concern the finite synchronous common-owner event model of `MILESTONE.md`, not an adaptive Architect strategy or a kernel-checked height-three theorem.

The endpoint containment argument is valid in this model. An AC first cut before the first AB cut creates the directed three-owner turn cycle. After the final AB first-owner cut, the terminal AB clock prevents A from producing another common event until the necessary suffix completions; those completions already require AC's final A cut. Therefore AC's marked span must lie inside AB's marked span on A's ordered event sequence. The interval-maximum identity then yields `max(X_AC) ≤ max(X_AB)` for nonempty adjacent-height profiles.

The flat adapter supplies the converse under its stated flatness assumptions. I checked the six-stage construction symbolically, including the extreme host positions p=0 and p=the last gap, unequal AB/AC/BC cut counts, arbitrary positive flat height h, and strict inequality between the two maxima. B's shared opening makes the phase configuration `(A,A,C)` in `(AB,AC,BC)`. The AC loop then alternates permitted A/C events. A's last AC mark closes the AB host interval; the earlier, separate maximum-height gap guarantees its maximum is exactly `max(X)`, including when `max(Z)` is strictly smaller. The BC loop alternates permitted B/C events, and completion of both C pairs releases the remaining AB suffix. All B/C event gaps are h, so every nontrivial marked-subsequence interval has the required maximum h irrespective of the different cut counts.

This proves the stated iff in the event model: with all four non-A roles flat at h, compatibility is equivalent to `max(Z) ≤ max(X)`. A global height bound K must of course dominate h and both input profiles when the theorem is instantiated at height K. The construction's role restrictions are material: in uniform data, BC's first-owner profile is the same generally nonflat X, so the flat adapter cannot be substituted as a proof of that uniform instance.

The top-separator construction also matches the model. Its inserted C event replaces the old C completion exactly when both left C-pair clocks are terminal, restoring the same first-owner permissions. The subsequent B bridge resets AB. First right events of gap H give the required separator to every owner; the existing left and right gaps are at most H, so all spanning maxima are H. Second-owner subsequences receive an extra bridge cut and therefore two separator gaps, while first-owner subsequences receive one separator gap. The hypotheses that both input schedules use heights at most H and that H is positive are essential.

The finite interface count is correct: one active role has a required closing height q and a current maximum m with `0 ≤ m ≤ q ≤ K`, giving `K(K+3)/2` active states, plus unstarted/exhausted. At height three this is eleven possibilities per role. The concatenation statement explicitly requires identical pair cursors/stream slices as well as matching local states. Removing that cursor requirement would make the claim false; the note correctly does not do so.

Section 5 now states the correct causal condition. A finite-valued statistic may inspect an unbounded index chosen by a predetermined function of one completed residual history. Numerical bounds on selected indices are sufficient, but not necessary. The unresolved issue is an unrestricted later external selector that was not part of that one-history function or a precommitted finite selector family. If a selected cut might be absent, its existence flag must also be retained in the observation. Predicting an entry in each separate game still does not prove the entries agree or that the resulting shared event order is legal.

I found no mathematical defect in these scoped construction arguments. Their remaining promotion steps are explicit: formalize the event model and the all-length constructions, then establish the required correspondence to the actual game scripts and a legitimate coherent-selector strategy. The existing Python checks test the implementations, and this review checks the general proof; neither supplies the missing adaptive or ordinal theorem.
