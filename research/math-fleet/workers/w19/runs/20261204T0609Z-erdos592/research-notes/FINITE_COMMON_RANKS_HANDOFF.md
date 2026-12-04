# Finite joint neighborhoods in a proposed ordinal Ramsey countergraph

The main Lean declaration is `W19PrincipalCommonRanks.all_arities`. Fix a nonempty countable well-order of type α = ω^(ω^γ), where γ ≠ 0. Let S be any suborder of order type at least α in a well-ordered graph. If S has no independent subset of type α, then for every finite k and every θ < α, some k distinct vertices in S have a joint neighborhood inside S of order type strictly larger than θ. Every vertex in the selected k-tuple lies in S. This conclusion applies to arbitrary simple graphs.

The definition `W19PrincipalGuardCenters.LawAt α k` spells out the host, set and threshold quantifiers. The definition `W19FiniteGuardGrid.Rich` contains the finite injection and its internal common-neighbor set. The kernel proof of `all_arities` discharges the arity-zero case and the complete successor induction. Its mathematical inputs are the stated countability, order and graph hypotheses.

At γ = ω, `W19OrderedBicliques.alternative` gives an induced embedding of the complete bipartite graph with sides Fin k and β.ToType for each β < α in a triangle-free countergraph. The image lies in the particular S and the β side is strictly increasing. The theorem also covers empty sides. For positive β and k, triangle-freeness excludes chords on each side because that side has a common neighbor. The proof uses an extra guard for the empty-side cases.

## Why the finite induction works

Suppose the statement for k centers already holds on every full suborder. If the next-arity common neighborhoods were all bounded in type by θ, choose an additive-principal width X = ω^κ strictly larger than θ and ω, but smaller than α. Enumerate the source by a surjection z from the natural numbers. For each n the required capacity X · type(Iic(z n)) is below α by multiplicative principality.

On successive order tails choose an injective k-tuple whose common neighborhood has this required capacity. Every coordinate of the tuple sequence is strictly increasing. Each coordinate therefore occupies a set of type ω. Embed consecutive columns of width X indexed by Iic(z n) into the joint neighborhood. Trim every column to its full width while avoiding all k coordinate ranges. This guarantees that any chosen point is distinct from every center used in every other column.

Enumerate the countably many columns and select one point from each. At each finite step an earlier point, adjoined to the k guards of the current column, gives a genuine injective (k+1)-tuple. The forbidden neighbors of the earlier point within the current column belong to that tuple’s common neighborhood. The assumed θ bound and principal width leave a choice after all finitely many earlier exclusions. The resulting set is independent. From the nth row, every earlier segment of z(n) embeds into the selected set, and the enumeration is onto. The independent set therefore has the full order type α, contradicting the countergraph. This proves the successor case.

## Checked specializations and preceding reductions

- `W19BlockResidual.fuse` at γ = ω actually constructs the independent union when every full suborder R admits, at every finite prescribed rank n, an independent block of that rank whose joint non-neighbors in R still have full type. Its contrapositive localizes failure to a single R and a single finite tower rank.
- `W19PentagonObstruction.pentagon_centers` gives a full center set in any triangle-free first-limit countergraph. Every edge between these centers lies in induced pentagons with an entire full-order set of possible opposite vertices. All five vertices of each pentagon lie in the specified S.
- `W19EventualFans.bounded_witnesses` gives nested full sets U ⊆ R. Every v in U has a fixed bound for all its neighbors in R. For any finite k, every sufficiently late y in U still shares k distinct neighbors with v below this same bound.
- `W19CliqueSubdivision.contained` constructs a countably infinite once-subdivided complete graph as an ordinary subgraph, with a strictly increasing independent sequence of branch vertices. `W19InducedSubdivision.inside` gives an induced embedding under finite codegrees. `W19OmegaInducedAlternative.alternative` gives the induced alternatives K₂,ω or this subdivision.
- `W19UniformCodegree.local_alternative` in fact shows that finite codegrees alone suffice for the positive first-limit result. The statement allows a common bound of any proper ordinal order type and does not require triangle-freeness.
- `W19FiniteCommonRanks.cofinal_common` and `W19OrderedBicliques.alternative` give the explicit first-limit arity induction and its order-preserving bipartite realization. The general result uses the prefix-row construction of `W19PrincipalCodegrees`, which also gives the pairwise canonical specialization.

## Remaining question

The tuples may vary when either k or θ changes. These finite conclusions provide no compatible infinite tuple, nor an independent set of type α in an arbitrary triangle-free graph. The original Erdős 592 theorem still has its two upstream placeholders. A concrete route back to a positive proof at γ = ω is to produce mutually independent cofinal-rank blocks. In the formulation of `W19BlockResidual`, one must show that an independent block of each required rank can preserve a full common non-neighbor residual in every full S. The above common-neighbor theorem imposes structural constraints on any purported failure of that step. Schipperus’s different game proof and the existing shared-tree work are indexed in `CLASS_C_OMEGA_HANDOFF.md`.

The accompanying JSON contains module names, exact source and audit hashes and native summary hashes. The corresponding `receipt.json`, `compile.log` and `audit-summary.json` live in the worker verification directories. These are local helper checks against pinned Lean and Mathlib. The canonical upstream checker has not accepted the whole target.
