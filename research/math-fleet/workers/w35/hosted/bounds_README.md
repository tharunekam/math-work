# W35 supplemental bounds verification

This packet compiles `Chain7841Bounds.lean` against the same pinned ancestor and
runtime used by the six successful helper checks. Its scope is
`bounds_validation_only`. The four declarations establish abundance estimates
and elementary consequences of the q = 7841 divisibility hypothesis; they do not
state the final exponent exclusion or the catalogue target.

## Files to commit on research/math-fleet/w35

| Local source | Repository destination |
| --- | --- |
| `w35-work/Chain7841Bounds.lean` | `research/math-fleet/workers/w35/bounds/Chain7841Bounds.lean` |
| `hosted-draft/bounds_packet.json` | `research/math-fleet/workers/w35/hosted/bounds_packet.json` |
| `hosted-draft/bounds_verify.py` | `research/math-fleet/workers/w35/hosted/bounds_verify.py` |
| `hosted-draft/helper_verify.py` | `research/math-fleet/workers/w35/hosted/helper_verify.py` |
| `hosted-draft/bounds_check.yml` | `.github/workflows/math-fleet-w35-bounds-check.yml` |

The existing `verify.py`, archived installer, six-helper manifest and six-helper
workflow remain unchanged. Optional review artifacts are `bounds_review.json`
and `bounds_expected_types.lean`; neither is a submission proof.

## Shared implementation and exact type checks

`helper_verify.py` now accepts a small verification profile. Its default still
requires exactly q = 7873, 8513, 8761, 9433, 9473, 9833 and their original balance
theorems. `bounds_verify.py` supplies the supplemental source identity, four fixed
type expectations and bounds-specific receipt labels. Canonical prerequisite
restoration, library configuration, compiler identification, staged-module
archival, environment cleanup and positioned axiom parsing use the same engine.

For each bounds theorem, the compiler checks an `example` whose entire expected
forall type is assigned the bare fully qualified theorem constant. Expected
types are fixed in the driver, root-qualify `Nat`, `Rat`, `Finset`, `Nat.Prime`
and `False`, and are independently hashed in the manifest. They are not inferred
from the candidate at verification time. The four identities are:

- `OMA.W35.w35_weighted_abund`
- `OMA.W35.w35_master5_even`
- `OMA.W35.w35_fin32`
- `OMA.W35.w35_q7841_five_and_lower`

The source must declare exactly those four theorems and import exactly the pinned
canonical ancestor. The inherited narrow source restrictions reject proof holes,
custom axioms, unsafe definitions, metaprogramming declarations, extra output
commands and unapproved compiler options. Each theorem receives a fresh positioned
`#print axioms` audit. Allowed transitive axioms remain only `propext`,
`Classical.choice` and `Quot.sound`.

## Pins and command

- Checker: `63f27075cfded77d0dadcdac59b3e8782c48f667`
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Lean: `leanprover/lean4:v4.33.1`
- Frozen bounds source SHA256:
  `28d126ebeb53f907a28ff2592659ff728fea56f82c240b579f36325fbd72a5fc`
- Fixed expected-types SHA256:
  `ab443a48e9d9a04b51833add94e4dcb3a6da871375e0f2fbe44ec6075c338d43`

```sh
python3 -I evidence/research/math-fleet/workers/w35/hosted/bounds_verify.py \
  --evidence evidence --checker checker --formal formal --results results
```

The workflow is restricted to `tharunekam/math-work` and the w35 branch. It has
`contents: read`, disables persisted checkout credentials, retains the original
action and installer pins, and uploads sources, exact commands, hashes, complete
compiler logs and axiom reports even on failure. Only bounds files or their shared
verification dependencies trigger it. No cache was added. The helper-driver edit
also triggers the existing six-helper workflow as a regression check.

Successful bounds output has `scope: bounds_validation_only`,
`status: bounds_validated` and `bounds_checked: true`. Regardless of outcome,
`official_checked`, `target_complete` and `upstream_merged` remain false.

## Review performed before publication

Python syntax checks passed. All four fixed type expectations match the frozen
source headers after notation and whitespace normalization. The four positioned
audit markers are internally consistent. The workflow's branch scope, read-only
permissions, pinned actions and unconditional artifact steps were inspected.

All six existing helper source identities and staged outputs are unchanged under
the default profile. Their actual successful JSON compiler receipts from run
47408180310 were reparsed successfully, covering all 19 theorem declarations.
The source-masker, six-helper packet validator, canonical restoration and
configuration functions, and axiom parser are AST-identical to that successful
driver; `verify.py` is byte-identical. These are preparation checks. The four new
bounds proofs still require the hosted Lean run.
