# E107 semantic range reducer R2 — session 3823

This is a new conditional semantic reduction of the exact registered H2. It
uses the original `E107Copy91.Refuted` predicate, whose meaning is that no
valuation satisfies the selected 9538-clause basis with the original fourteen
unit clauses for the specified case. All four finite case obligations remain
explicit:

| Hypothesis | Actual case indices | Count |
| --- | --- | ---: |
| H1 | `0 ≤ i < 256` | 256 |
| H2 | `256 ≤ i < 512` | 256 |
| H3 | `512 ≤ i < 768` | 256 |
| H4 | `768 ≤ i < 990` | 222 |

The partition theorem yields every `Fin 990` case. The already proved semantic
assembly then gives the registered H2. The hypotheses do not mention the target,
do not assert that a search succeeded, and are not assumed to have been solved
by preparation of this reduction. This package does not resubmit the earlier
Boolean-dispatch reducer.

The native preflight is complete in `local-complete.json`: unchanged static
lint, the original-module range composition, the complete flattened private
source, and an external importing-module interface check all passed their
recorded gates. Both the range composition and flattened source passed an
independent kernel replay. Canonical stock acceptance remains a separate,
not-yet-run gate.

## Source and visibility

`prepare.py` reads the numeric foundation from immutable checkpoint
`2c5ca191a5326ece13f334c262bce79f8d816863` and the semantic assembly from claim
`994b07012884966ca2fafb731deb3ad5de0731f9`. The canonical target is prepared
against upstream `3d96681afa87100030a8c6adcfb96fe47748ba1f`, with exact parent
blob `d059dd3b395b1106ce8620566f0614a5247c4f27`.

The exact canonical path is:

`reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2.lean`

Every retained component has its original Git blob, SHA256, byte count, and
transformations listed in `preparation-manifest.json`. Changes are mechanical:
remove custom imports and diagnostic commands; make auxiliary data private;
make inferred generic type parameters explicit; scope numerical elaboration
options to declarations; and omit the unused CopyCore string decoder and its
certificate theorem. The original selected mask, packed basis, ordered case
words, unit projection, semantic predicate, geometry, classification, and
resolution soundness are retained. The flattened module must check every
retained proof again.

The original registered-parent, sixteen-label obstruction, W9061580/W9061629,
b95b, 92ea, a639, and certificate/solver authors retain credit. This session
contributes the semantic composition, range split, and source packaging.

## Child interface

The canonical reducer namespace exports `trace_start`, `trace_extend`, and
`trace_finalize`. Explicit data arguments use only `Nat`, `Nat → Nat × Nat`,
and `List Nat`. Private predicates appearing in inferred goals remain
reducible; a child can construct the certificate by theorem application and
prove the decidable checks with kernel computation without naming private
support types. The final theorem concludes the actual semantic refutation
predicate. No bound on trace multiplicity or successful search is assumed.

`checks/ChildImportSmoke.lean` is a separate importing-module check of this
interface. Its diagnostic counterpart imports `ReductionR2Diagnostic`.
The smoke theorem only verifies external name/type visibility; it does not
claim to refute a case.

## Verification boundaries

The root runs the unchanged static linter from an isolated canonical checkout.
Raw attempts, including the correction making two noncomputable definitions
private, are preserved under `static/`. Attempt 003 passed for candidate SHA256
`0b7a5bee434d46ccdf614e83a20e36f368a5b49abaf551540556b6de75570a39`
(322,946 bytes).

`ReductionR2Ranges` is the small composition theorem over the original verified
modules. Its strict compiler returned zero. An initial OS address-space limit
prevented worker startup, and the next observer initially rejected a wrapped
axiom report despite compiler success; both incidents and raw streams remain
under `local/`. The separate reconciled receipt authenticates that successful
compile without rerunning it.

`ReductionR2Diagnostic` checks the complete flattened private support against
the exact literal H2 projection. It is an Init-only diagnostic, with its
canonical import intentionally replaced by the literal parent projection.
It cannot establish canonical stock acceptance. Native diagnostic compilation,
independent kernel replay, external child-import checks, and the future
unchanged canonical stock checker are distinct gates recorded in their actual
receipts. No official acceptance or unconditional registered-H2 proof follows
from static lint or source preparation alone.

The complete diagnostic compiled strictly in 63.460 seconds and independently
replayed in 40.593 seconds. Its five named exported theorem reports contain only
`propext`, `Classical.choice`, and `Quot.sound`. The external child-import check
compiled and replayed after replacing an inappropriate closed-goal computation
in its generic empty-batch test with definitional reflexivity. That repair
changed only the smoke test; the canonical candidate stayed byte-identical.
