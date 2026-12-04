# Physical budget normalization: explicit composition repair

**The repaired source is uncompiled.** This packet addresses exactly the three
reported errors in `PhysicalBudgetNormalization35Review` from actual hosted
run `47259166210`. The unchanged earlier packet remains frozen.

## Observed failure

The old source SHA-256 is
`f3187f21f4513d4867f855c73c9444dbe0e0d12f3e872c69ea5e87227b1ca4f1`.
It exited 1 after 3.0037842369999908 seconds. At source lines 79, 82 and 84,
Lean inferred the holes in `preserves_comp _ _` from the expected result as
`transform g` and the identity function. The supplied preservation hypotheses
then had the wrong types for those unintended functions.

The complete actual receipt is preserved under `reference/`; its SHA-256 is
`5236ce8a615969b250b2f9b3d5ceae00e07fcb3c67e632855076267fa8ca01d2`.
The run's partial audit emitted 149 reports, but overall helper acceptance was
false. `compiler-diagnostic.json` preserves the exact three messages and module
row. The copied BudgetNormalization, PhysicalSymmetry and Geometry dependencies
match sources that did compile in this actual run.

## Exact repair

Only three branches of the existing `transform_preserves` proof change:

| D4 case | Explicit outer function | Explicit inner function |
| --- | --- | --- |
| `rot180` | row reflection after transpose | row reflection after transpose |
| `reflectColumns` | transpose | row reflection after transpose |
| `antiTranspose` | row reflection | transpose after row reflection |

Each branch first uses `change` to display the existing transformation's full
function expression, then supplies both function arguments to `preserves_comp`.
The existing `hRT`, `hTR`, transpose and reflection preservation proofs provide
the hypotheses. The result differs from the displayed goal only by ordinary
function application reduction.

All definitions, all 16 theorem statements, imports and axiom-print commands
remain byte-identical. Every other proof branch and theorem body is unchanged.
No new premise, helper theorem, axiom or admitted proof is added. The physical
packing hypothesis and explicit budget admissibility assumptions are retained.

New source: 10240 bytes, SHA-256
`c8fd6b1893ab6d9d58f0e78b1d88a58e5bb116617fc6763cb5a09afe26a2a048`.
`source.diff` gives the complete three-branch delta. `verify_repair.py` checks
that exact delta, the declaration inventory, copied dependency identities and
real failed receipt. It does not run Lean or repeat a finite geometry audit.

After freezing, the read-only check is:

```sh
python3 -B c3333-physical-budget-normalization-review-v2/verify_repair.py --check-manifest
```

A genuine new Lean run remains required. No full target, certificate connection,
case exclusion, official acceptance or publication readiness is claimed. No
network, solver, shared worker/STATE/CONTROL/lease action or frozen-file change
occurred during this repair.
