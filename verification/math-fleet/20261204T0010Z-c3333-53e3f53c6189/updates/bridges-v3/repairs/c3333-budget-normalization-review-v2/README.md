# Budget normalization: focused Fintype repair

**The repaired source is uncompiled.** This packet fixes the one reported
BudgetNormalization error from actual hosted bridge run `47255646826`.
It does not claim kernel acceptance, an official target check, or a new result
about physical packings.

## Observed failure

The prior source, SHA-256
`d3f53d4f4e2f24434d4e2915e1fb2715b2ff50282f722afc13472d12641cd41c`,
ran for **128.31048478399987 seconds** and exited **1**. The compiler reported
one error at line 34 in `deriving DecidableEq, Fintype`: the generated
completeness proof could not rewrite membership in the Finset built from
`D4.enumList`; the diagnostic identifies a transparency mismatch between
`D4.enumList.Nodup` and `(↑D4.enumList).Nodup`.

The complete actual receipt is preserved unchanged in
`reference/bridge-v2-research-helper-receipt.json`, SHA-256
`140b2bf45054b89b6cb3cf695785d29fe5bd50a6f9818c32145935b58135214e`.
`compiler-diagnostic.json` extracts the failing row and the dependent module's
skip row. The partial audit observed only 53 dependency reports; the
whole request failed. The absence of further reported Budget errors does not
establish acceptance of its other declarations.

## Exact repair

The source retains `deriving DecidableEq` and defines its Fintype instance
explicitly after the unchanged eight-element `allSymmetries` list:

```lean
instance : Fintype D4 where
  elems := allSymmetries.toFinset
  complete := by
    intro g
    apply List.mem_toFinset.mpr
    cases g <;> simp [allSymmetries]
```

This avoids the failing generated `enumList`/nodup rewrite. Completeness is
proved as ordinary membership in the original explicit list, one constructor
at a time. `List.toFinset` and the derived decidable equality are computable;
there is no classical or opaque enumeration choice. The original constructor
and symmetry order is preserved for the finite `decide` checks.

The **generated instance implementation changes**. Every explicit original
definition, all 42 theorem statements and bodies, all literal tables, all
axiom-print commands, imports, heartbeat limit, and recursion limit remain
byte-identical outside this small replacement. `source.diff` is the complete
delta. No new theorem is added and no premise is weakened.

The dependent `PhysicalBudgetNormalization35Review` source contains no
analogous deriving-Fintype or enumList construction and is unchanged. The
actual V2 scheduler skipped it because both BudgetNormalization and
PhysicalSymmetry failed; it remains uncompiled.

## Status and reproducible static check

New source SHA-256: `5e30ba167a36dd86e81c455f6cc14ed9be5ea6e43827106c3f451bfc81cbca2d`.
The exact theorem inventory remains 42. The finite domain remains the original
207 directed admissible budgets and 40 D4 representatives. The geometric
admissibility premises and all physical/CNF/certificate scope limits are
unchanged. This packet does not repeat the prior finite enumeration audit.

`verify_repair.py` checks the exact replacement, the unchanged declarations and
tables by source identity outside the replacement, the genuine failed receipt,
source provenance, and the frozen original inputs. It does not run Lean or a
solver. Once frozen, its read-only verification command is:

```sh
python3 -B c3333-budget-normalization-review-v2/verify_repair.py --check-manifest
```

A new real Lean run and complete allowed-axiom audit are still required. No
network, SAT search, shared worker/STATE/CONTROL/lease mutation, or alteration
to the frozen original packets occurred during this repair.
