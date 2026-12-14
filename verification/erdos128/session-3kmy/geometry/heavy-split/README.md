# HeavyMesh linked decomposition candidate

Status: **uncompiled and unactivated**. This directory contains a proposed replacement for one owned Lean module. It does not establish kernel acceptance, a complete donor, or a registered theorem.

The candidate derives from `a566d2f8ce0a2c83cfb3bdc16dc7d767861f9971`, tree `152d47f6394e2304697e8acb77f9ac50963857bf`. The generator authenticates all 58 geometry source bindings and the previously authenticated finite-data report before writing the draft. No repository files or Git refs are changed.

## Files

- `HeavyMesh.lean`: complete proposed replacement for `lemmas/E128Session3kmy/Geometry/HeavyMesh.lean`.
- `HeavyMesh.patch`: exact patch from the immutable source.
- `source-manifest-candidate.json`: geometry manifest with only the HeavyMesh source binding changed semantically. It must be frozen against the eventual source commit before use.
- `build_draft.py`: deterministic local generator and preservation checks.
- `draft-review.json`: bindings, partition metadata, preserved statements, and outstanding verification requirements.
- `pinned-lemma-references.json`: exact Lean/Mathlib source lookups for the structural proof lemmas. These lookups do not constitute elaboration or a Lean check.

## Mathematical change

The original `linked` theorem asks whether the generated output rows match the archived cells using the original 1,006-entry assignment list. The draft proves the same Boolean equality by combining eleven smaller Boolean equalities.

An inductive `W160RouterFinal.links_append` lemma combines two successful matches. Its hypotheses require both original matches to return true; it introduces no new mathematical premise into `linked`.

The two six-child identities for `children884` and `children883` use `List.ofFn_cons` and `List.ofFn_zero` on abstract vector entries. The output identity then uses the original `output` definition, `List.flatten_cons`, `List.flatten_nil`, `List.append_nil`, `List.map_append`, and `List.map_map`. It does not prove the 885-node structural equality by a second monolithic decision computation.

The first five chunks prepend vertex 29 to outputs 878–882. The last six prepend vertices 29 and 30 to the six children of output 883. Every chunk uses an exact contiguous slice of the original assignment list and an ordinary `decide +kernel` proof. The original assignment declaration remains byte-identical; a reflexivity proof identifies it with the concatenated literal slices.

| Chunk | Output | Prefix vertices | Rows | Assignment interval |
|---:|---|---|---:|---|
| 0 | out878 | 29 | 186 | [0, 186) |
| 1 | out879 | 29 | 174 | [186, 360) |
| 2 | out880 | 29 | 177 | [360, 537) |
| 3 | out881 | 29 | 12 | [537, 549) |
| 4 | out882 | 29 | 12 | [549, 561) |
| 5 | out864 | 29, 30 | 80 | [561, 641) |
| 6 | out866 | 29, 30 | 121 | [641, 762) |
| 7 | out869 | 29, 30 | 69 | [762, 831) |
| 8 | out875 | 29, 30 | 9 | [831, 840) |
| 9 | out876 | 29, 30 | 5 | [840, 845) |
| 10 | out877 | 29, 30 | 161 | [845, 1006) |

The largest chunk has 186 rows. The total remains 1,006 rows and 10,060 vertex-membership checks. This row bound alone does not establish any memory or running-time bound for Lean.

## Preserved statements and data

The generator checks that the original `assignments` declaration, `topDen`, `topNum`, `topSpan`, and the complete `heavy_mesh` block remain byte-identical. The `linked` theorem type is unchanged. The archive, graph sources, imported modules, heartbeats and recursion options are unchanged. The proposal adds no module or import, so the existing full-bundle module count is preserved.

Twelve informational `#print axioms` commands follow `topSpan` and the eleven chunk theorems. Their appearance in compiler stdout identifies completed declarations if another resource failure occurs. They do not change any theorem type or proof body and do not replace the required independent kernel checks or the separate two-theorem axiom audit. The original final `heavy_mesh` axiom print remains unchanged.

## Outstanding checks and activation boundary

The root authenticated the RSS-gate failure artifact `16735941538` from run `49255883608`: HeavyMesh compilation exceeded the 9,028,239,360-byte budget with a sampled peak of 9,029,701,632 bytes. Both compiler streams were empty, so the failure does not identify a particular declaration or a mathematical source error. The previous address-space-capped import failure also does not establish a source error.

Before this candidate can be accepted, the exact bytes must be pinned in a fresh source commit and manifest. The hosted diagnostic must preserve all 54 inherited source/object bindings, accept only the explicitly pinned HeavyMesh change, compile strictly, run the independent kernel check, and retain the exact named-axiom gate. The full verifier and endpoint contracts remain required afterward.

No local Lean executable was available for this draft. Possible elaboration or strict-lint details remain untested. The eleven chunk proofs, the 1,006-label reflexivity proof, and the completed object's independent kernel replay still need actual resource measurements. The finite-data report is a debugging aid; every proposed Lean fact still requires a genuine Lean proof and kernel acceptance.

## Reproduce the candidate

From `/workspace/scratch/40f6322d81f9`:

```bash
python3 -I heavy-mesh-linked-contingency-draft/build_draft.py
```

This reads the immutable Git source and local authenticated report, then writes only this draft directory.
