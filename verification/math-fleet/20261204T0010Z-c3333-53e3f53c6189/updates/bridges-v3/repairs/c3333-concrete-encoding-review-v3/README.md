# Concrete catalog V3: explicit component equalities

This isolated packet addresses the actual errors from bridge run
**47255646826**, evidence commit
`52c8169a6a2179a7942c6aac32ac6b0111738bde`.
The V2 source has four `omega` failures at line 158 in
`internalCode_injective` and four at line 165 in `holeCode_injective`.
The complete genuine failed receipt is preserved as `failure-receipt.json`.

**V3 has not been compiled.** No new kernel or official acceptance is claimed.

## Exact repair

Only the bodies of the two injectivity theorems change. Each now:

1. Proves equality of the quadrant tags separately. The sixteen pairs of
   `Fin 4` values use `rfl` for equal tags and the existing numeric-range
   contradiction for unequal tags.
2. Keeps the original `same` code equality in the outer proof, and explicitly
   derives equality of the quadrant values as a Nat equality.
3. Unfolds the numeric code in `same`, then proves each coordinate equality
   as a separate Nat goal. Row equality is retained for the column proof;
   column equality is retained for orientation proofs.
4. Constructs the original tuple equality explicitly with `Prod.ext` and
   `Fin.ext`, instead of handing the entire tuple/conjunction goal to `omega`.

All eleven theorem statements, definitions, numeric formulas, imports and
axiom-print declarations are unchanged. The other nine proof bodies are
unchanged from V2. The source diff is complete and is limited to these two
bodies. No added assumption, arithmetic rule or finite oracle is introduced.

## Identities

| Item | Bytes | SHA256 |
|---|---:|---|
| Frozen V2 source | 8055 | `b58e832c8b344d31dab50b46bd98d3cbb9debd16270e9a676f80f58a410a7123` |
| Revised V3 source | 8657 | `8705d5abad67593147198062226e8e70af445e9288d49b9aeb27714f11483a28` |
| Genuine V2 failure receipt | 101923 | `140b2bf45054b89b6cb3cf695785d29fe5bd50a6f9818c32145935b58135214e` |

`reference/` contains the exact V2 source and manifest. The prior V2 manifest
SHA256 is `ee650e9eef4250c3de4858256824b44da9ef04587dc5967d8f99e499a9be98b7`.
The failed request SHA256 is
`961bc3cb2821b01c70fc5c0206fa3214fd4e8da6f3192e1491b7ef9182ae26b1`.

An independent source review found no concrete tactic-shape blocker, but a
fresh hosted compile and eleven axiom reports are still required. This packet
performs no local Lean, network, solver, finite correspondence rerun, worker,
lease or STATE operation. Every earlier frozen source and packet remains
unchanged. The mathematical scope and remaining formal obligations are the
same as in the original concrete-catalog packet.
