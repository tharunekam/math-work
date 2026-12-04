# Concrete catalog proof repairs after the real hosted failure

This isolated V2 packet repairs the five compiler errors reported by actual
bridge run **47252792334**, at evidence commit
`35220c9273e885bfc4b464d3c82ddd8a871c9ae4`. The run compiled six preceding
dependencies, then failed while compiling `ConcreteCatalog35Review`.

**The revised source has not been compiled.** This packet contains source
repairs and the exact failed receipt; it makes no kernel, official-target,
full-root, or publication-ready acceptance claim.

## Exact identities

| Item | Bytes | SHA256 |
|---|---:|---|
| Original source | 7881 | `476d23b8aa53df79aa544065155b8700c025259c41d0304919de4b6875e61eb1` |
| Revised source | 8055 | `b58e832c8b344d31dab50b46bd98d3cbb9debd16270e9a676f80f58a410a7123` |
| Genuine failed receipt | 27010 | `546291bbfb8bf779e4a6c478c0b67fd99a6af5dbae9a1931ac50915b72e39996` |

The unchanged original packet manifest is
`8662421f34eff09d1ec26cbfb064fbab1d29fcad179ec6a29395825ca9467cef`.
The failed request digest is
`4e0ae7fdbe8c81716ce614c29634d81be898820d93478b994a732fd7b1fb9f8d`.

## Reported errors and targeted changes

| V1 line | Actual compiler error | V2 change |
|---:|---|---|
| 75, 86 | `dsimp` made no progress | Remove the redundant `dsimp [p]` after applying `mem_shape`; retain the explicit coordinate witness proof. |
| 159 | `omega` could not prove internal-code injectivity | Split the two `Fin 4` quadrant tags, simplify the fixed offsets, then run the original symbolic coordinate arithmetic. |
| 166 | `omega` could not prove hole-code injectivity | Apply the same quadrant-tag split before row-major arithmetic. |
| 174 | `omega` could not prove internal-code/hole-code disjointness | Apply the quadrant-tag split before comparing the two ID ranges. |

The three arithmetic repairs introduce at most sixteen small cases each. Only
the quadrant tags are enumerated. Internal row/column/orientation coordinates
and hole coordinates remain symbolic. Inside a quadrant the internal index is
between 0 and 899, while the hole index relative to the common block start is
between 900 and 1188. Consecutive quadrant blocks are 1846 apart. These same
ranges justify the original theorem statements; no mathematical defect or
reason to weaken a statement was found.

The original one-shot `omega` calls had to infer equality or separation of the
sparse quadrant digit simultaneously with the remaining mixed-radix digits.
The revised proofs expose the four quadrant values directly, leaving the
ordinary mixed-radix and interval cases for `omega`. This is a proposed Lean
tactic repair, not evidence of completed elaboration.

## Unchanged semantics and evidence boundary

All eleven theorem headers are byte-identical to V1, including all binders,
hypotheses, and conclusions. Definitions, numeric constants, imports, and the
eleven axiom-print declarations are unchanged. `source.diff` contains the
complete source change. `reference/` preserves the original source and packet
manifest. `failure-receipt.json` is a byte-exact copy of the actual failed
receipt, with its false success flags retained.

No catalog mapping or CNF audit was rerun: the original frozen finite audit and
its mapping files remain unchanged. No local Lean, network, solver, lease,
STATE, worker source, frozen V1, or V4 mutation was performed. A fresh genuine
hosted compilation and axiom audit of this exact source are still required.
The original shared-ID, numeric clause correspondence, non-core semantics,
certificate-composition, and remaining-budget-orbit obligations are unchanged.
