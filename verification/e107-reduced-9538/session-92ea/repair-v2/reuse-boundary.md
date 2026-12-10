# Reuse boundary with the lazy checker

Session `sess-20261210-0026-92ea`; read-only review of published work at shared head `c40447aba6f97e4a99d3c8ff96ea14d4e460b3be`. No change to the separately owned selector/trie optimization scope.

## The exact obligation matters

The four registered hypotheses retain the frozen predicate:

```lean
splitChecks (caseDB selectedBase (unitsAt i.val))
  (fun _ => hybridTrace i) (splitHints i.val) = true
```

The other candidate uses `LazyResolution.caseDB selectedTree`, a different database and replay, and a correspondingly changed semantic bridge. Its source blob is `72c76732a8ca4425c3a714d7e4bf1a58173b2833` at `verification/e107-reduced-9538/session-b95b/hosted/proof.lean`.

A proof that the new checker accepts does not by itself prove that this particular frozen checker and trace return true. The other approach can still prove the registered H2 directly after its complete canonical verification.

## Verified facts that can be reused within their actual scope

- `optimized_array_v3.lean` (blob `bb7541ab15e1a6d9ca82dd7e7c6af9e0d09cef1a`) proves preservation of `All P` under trie/list construction, reads, updates, and pushes. These are property-preservation facts. No published theorem in the inspected versions establishes `(PArray.ofList xs).get? i = xs[i]?` or the corresponding positional read/update simulation.
- `optimized_lazy_checker.lean.inc` (blob `55aa54bc06ce66d27b77171dd3c0dd91b24a2e27`) proves `valid_replay` and `traceChecks_sound`. The latter takes acceptance of the new checker and derives non-validity of a satisfying valuation.
- Its `valid_of_reader_case` transports validity of the original starting database, given `(List.range count).map reader = base.toList`. It does not equate database reads or replay results.
- `optimized_clause_eq.lean.inc` (blob `3c0fb4a92e30e0d58a2f88428e971821a8eb742c`) proves the genuine reflection lemma `clauseListEq_sound : clauseListEq xs ys = true -> xs = ys`. The published receipt has strict compiler and independent-kernel success for this generic theorem.

The concrete `packedRows_eq` for all 9,538 selected clauses still contains a `decide +kernel` obligation in the unverified candidate. The reflection lemma does not supply that premise.

## Narrow potential transfer

The original source already proves:

```lean
arrayReadOfListEq (a : Array α) (xs : List α)
  (h : a.toList = xs) (i : Nat) : a[i]? = xs[i]?
```

An accepted concrete `packedRows_eq` with the exact original clause type and data could therefore help rewrite the initial selected-clause lookup. The original Segment representation also carries exact lookup equality. This still leaves any new trie-update/replay correspondence and the binding of private types across modules.

The optimized pivot file replaces `Nat.log2` by `pivotSearch 11 mask 0`, but the inspected file supplies no proved equality or required bound. Resolution soundness for arbitrary pivots is enough for the alternative semantic proof, and is not enough to identify its reconstructed Boolean result with the frozen one.

## Why semantic soundness is insufficient

Unsatisfiability does not force an arbitrary supplied trace to be accepted. For example, positive and negative unit clauses for one variable are inconsistent, while an empty trace leaves a nonempty final unit clause and is rejected by the original empty-clause test. This is a mathematical explanation of the missing converse, not a newly recorded Lean receipt.

Before reusing the alternative checker to discharge an unchanged window, require a verified representation/replay simulation, the needed reconstruction/pivot correspondence, or a direct optimized-success-to-original-success implication. None was present in the published components inspected. Preserve the alternative worker's ownership and credit; do not weaken or silently replace the four current hypotheses.
