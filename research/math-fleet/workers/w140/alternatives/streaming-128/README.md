# Streaming resolution for the W140 Erdős 107 leaf

The kernel checks each exported clause as soon as it derives that clause. A list with the newest clause first stores the other local facts. The lookup proof covers every index, including missing entries. The checker extends the valuation invariant by induction on the remaining length. This transformation uses the W126 bounded-checker proof and the newest-first representation contributed by the W126/W140 semantic review.

The original W140 fast 128-row source is pinned at worker commit dc06d98b8ef8d65a84ef35051f97cc9b2d687566 and has SHA-256 8fc4aca775583640bf84be134e0642955fd630fe38fe60cbb35ef90ae1337f4d. Run the following with that file at FAST to reproduce this reserve candidate.

```bash
python transform.py "$FAST" streaming.lean
sha256sum streaming.lean
```

The resulting 523,851-byte source has SHA-256 25c338d8e9bd3f7cfdb8bab48df0d8f616b503eff6f01cc676c1216005aba897. The canonical linter recognizes the exact registered target and canonical parent import. Independent replay reconstructed all 8,339 learned rows, 193,113 antecedents and the empty clause, and the drat-trim C checker returned zero. The direct lookup audit verified all 11,749 within-block references. The newest-first layout takes 277,848 list positions in total for those reads, versus 735,682 in the earlier ascending layout. The 66 block-size boundaries and 2,725 cross-boundary certified clauses are unchanged.

The standalone pinned Lean 4.33.1 smoke checked the streaming soundness theorem, two contradiction examples and two rejected malformed examples. The receipt binds its source to a controlled import substitution from Mathlib to Lean; all arithmetic and proof declarations in the smoke are byte-identical. The theorem W140Blocks.extend depends on propext and Quot.sound. The full registered geometric submission requires its own canonical checker receipt.
