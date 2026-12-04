# Independent review of the recovered A164735 certificate architecture

Scope: the source archive recovered from Cryptokraken974's public commit
`df63e3199043aa671d8ca97f29b63614c24696dd`, as materialized under
`new-work/prior-kaprekar-full/A164735`. This is source review, not a fresh
Lean replay and not an official checker verdict.

## Replay behavior

`build.py` verifies the archived SHA256 source manifest, determines local
dependencies from the supplied graph, and invokes ordinary Lean on source
files in topological order. It does not invoke a SAT/SMT solver or accept an
external solver's answer. Its subprocess arguments are lists, not shell
commands. Its generated `.olean` files and logs go below the archive's
`build` directory.

For an actual independent replay, use a fresh build directory and `--fresh`.
Without `--fresh`, the script treats an existing `.olean` as completed and
does not prove that its bytes were produced from the hashed source. The
script verifies the Lean version string but leaves Mathlib identity to the
calling environment. The fleet's pinned runtime and original checker must
still provide the acceptance boundary.

An exact-token source scan over all archived `src/*.lean` files found no
`axiom`, `sorry`, `native_decide`, `unsafe`, `implemented_by`, `run_elab`,
`elab`, `initialize`, or `addDecl` occurrence. This scan is corroborating
evidence only; the kernel and final dependency audit remain decisive.

## Small arithmetic kernel

`Farkas.lean` defines integer coefficient rows and their dot product with a
valuation whose coordinate zero is one. A certificate contains natural
number weights. `valid_weighted` proves that a nonnegative weighted sum of
nonnegative rows is nonnegative. `insufficient` derives a contradiction
when the weighted row has a negative constant and all other coefficients
zero. This is an ordinary mathematical proof with no external oracle.

`Packed.lean` accelerates checking row cancellation without changing that
meaning. The polynomial-style integer encoding is proved injective at zero
when the sum of coefficient magnitudes is smaller than the packing base.
`packedReject` checks the encoding equality and the magnitude bound, then
derives the same contradiction. `Named.eqKey` and `Named.eqNorm` carry
proofs of each cached encoding and norm. The sample certificate declarations
use ordinary `by decide` on explicit finite arithmetic.

`FarkasToClause.lean` proves the conversion between a list of named row
claims and the generic weighted-sum hypotheses. The sampled Boolean proof
files (`H2Base0.lean`, `H2P0.lean`, and the joins) use direct propositional
proof terms, function application, and `Classical.byContradiction`.
There is no unproved Boolean refutation assumption in that architecture.

These small generic kernels are plausible reusable components for a new,
smaller certificate. Source review did not reveal a soundness defect in
them. Reuse must preserve attribution and licensing and receive a fresh
ordinary Lean replay followed by the actual registered-target checker.

## Size and target limits

The complete source archive is much larger than the unchanged official
512-KiB submission limit. Direct flattening or changing that limit is not an
acceptable route. The inspected H2 certificate files contain 8,603 named
certificate definitions with 3,130,533 bytes of raw witness-list text; the
README's 2,813 applied Farkas clauses refer to a smaller dependency closure,
not every archived definition. The `H2P` source family alone totals about
18 MB of propositional proof terms.

Potential compact reuse requires extracting only the actual dependency
closure or generating a fresh proof-producing certificate for the much
smaller exact arithmetic leaves. It cannot be inferred merely from the
archive's successful audit logs. The new exact no-nine query has 175
constraints and its compact Lean replay attempt is 37,992 bytes; it is a
more practical bounded feasibility check while certificate extraction is
investigated.

The archive's arithmetic `H2Unsat` is the exceptional-family exclusion for
the original histogram problem. It is not definitionally the recovered
two-leaf no-nine statement. A mathematically and formally checked adapter
is required before any reuse is treated as a proof of that leaf.
