# MSE 69180: verified Perkel-graph construction

The complete assembled Lean proof passed the unmodified official checker. It constructs a 57-node, 171-strut Perkel graph on the integer golden lattice and proves the required solid separation and socket contacts for the fixed vZome catalogue. The check exited successfully after 1,260.39 seconds and reported exactly `propext`, `Classical.choice` and `Quot.sound` as axioms of `OMA.solution`.

**Canonical acceptance is still pending.** The statement compiled and requires upstream human translation review. AlexxRussell's earlier signed statement and proof, receipts 13068 and 13067, retain filing priority. This continuation has opened no competing upstream submission and has created no publisher-ready marker. [Current status](completion-status.json) · [Held publisher handoff](UPSTREAM-HANDOFF.md) · [Coordination issue](https://github.com/tharunekam/math-work/issues/73)

## Exact checked result

The theorem establishes one common witness for all four conditions:

```lean
∃ m : Model,
  GoldenLattice m ∧ Combinatorial m ∧ GeometryValid m ∧ SolidSafe m
```

`GoldenLattice` places every physical center in ℤ[φ]³. `Combinatorial` identifies its full incidence relation with the Perkel graph on ℤ₃ × ℤ₁₉. `GeometryValid` checks each rod's named family, catalogue orientation, golden length and complete list of occupied mesh vertices. `SolidSafe` covers every pair of physical pieces, including full socket attachments and rods meeting at a common node.

| Unordered piece pairs | Count | Certified condition |
| --- | ---: | --- |
| Unrelated pieces | 24,681 | Strict separation of their closed occupied convex hulls |
| Rod and endpoint connector | 342 | Intersection equals the designated full socket polygon |
| Rods sharing a node | 855 | Intersection stays within the common connector |
| **All distinct pairs of 228 pieces** | **25,878** | **Exhaustive coverage** |

For unrelated pieces, 1,909 support intervals in 112 integer directions establish strict separating gaps. Affine inequalities on the finite vertex lists extend to the entire real convex hulls. The connector and attachment proofs similarly lift exact vertex inequalities to statements about whole solids. The comparisons use exact integer coefficients in the golden field, with no floating-point assumption in the proof.

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| [Statement](submission/statements/mse-69180.lean) | 40,797 | `a9d5a91d18241be40078acff687e109c118dfd6a162482947b776a5998b2ab21` |
| [Proof](submission/proofs/mse-69180.lean) | 502,167 | `36a3eff60fc36f342ef154f7f323c14f40eb651bd50d66d5273593fc6b394c50` |

The proof imports the exact statement and proves `OMA.solution : type_of% @OMA.S_mse_69180.main`. Both artifacts are below the upstream 524,288-byte limit. [Paired checker receipt](verification/official/accepted-pair.json) · [Raw proof verdict](verification/official/attempt4/proofs.verdict.json) · [Reproduction instructions and pinned versions](verification/REPRODUCE.md)

## Construction, review and credit

The W06 research team produced the native construction, coordinates and original geometric certificates at checkpoint `851335f56d78650ed78d5cb93aca5b8215d36769`. This continuation repaired and integrated the Lean sources, assembled the full statement and proof, completed the official check, and obtained independent source, packaging and receipt reviews. The original W06 artifacts and attribution are retained.

The native construction uses 17 families named in the original challenge. Its replay reaches the final centers with standard temporary short and supershort struts, hides the construction aids, and makes the 171 final joins. The recorded native renderer comparison matches all 228 objects to the certificate's exact geometry. [Native vZome file](reconstruct/Perkel-57.vZome) · [Construction preview](reconstruct/Perkel-57.png) · [Integration review](integration-notes.md)

The verified geometry is the maintainer's 2018 solid-connector catalogue, matched against stock vZome core 0.14.0. Exact reproduction using the 2011 revision-842 binary and mesh archive remains unverified. The original question's historical $57 offer is documented; present prize availability and first-solution credit are not established by this packet. [Original question](https://math.stackexchange.com/questions/69180/can-the-57-cell-be-made-in-vzome-without-strut-crossings) · [Source review](independent/completion-source-review.md) · [Historical renderer investigation](independent/completion-historical-renderer.md)

An independent reviewer checked the generated proof's data and assembly, its successful receipt, the exact staged inputs, the unchanged pinned checker files, Lean/Mathlib revisions and the final axiom report. The earlier failed assembly and its one-line elaboration-budget repair remain archived with separate hashes. [Packaging and receipt review](independent/completion-packaging-review.md) · [Machine-readable review evidence](independent/completion-source-evidence.json)

The next publication action depends on the earlier filing's observed disposition and the exact canonical statement and proof. Follow [UPSTREAM-HANDOFF.md](UPSTREAM-HANDOFF.md) before changing that hold. A research-repository merge preserves this evidence; upstream completion requires the actual canonical merge and correct attribution.
