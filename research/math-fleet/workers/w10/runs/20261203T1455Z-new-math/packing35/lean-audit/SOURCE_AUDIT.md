# Size-35 Lean certificate interface

This is research infrastructure for the exact A214294 target. No whole-board
size-35 UNSAT certificate has been obtained, and no root disproof is claimed.
The new conditional modules must also pass their own compiler checks before
they are described as checked helpers. The build ledger records that status.

## Actual pinned source recovered

Source: <https://gist.github.com/lania980/d11584bf26d7db324914902483df124e/974ab30ad358e7546d99539d1fcaf341867a228d>.

The fourteen published base64 chunks were downloaded and decoded, without
executing the supplied restoration program. Their concatenation is exactly
1,796,065 bytes, with SHA-256
`7b85a83b72a7e40801f5f16761d52c11637b067c29dab4f93f4c2539b6af71d3`.
The ZIP contains the expected 56 files, totaling 7,150,634 uncompressed bytes.
`archive-receipt.json` records every extracted file hash. The unchanged sources
are in `source/`; their original license and attribution are retained.

The archived official statement has Git blob
`8e6f47db25dce111b34a67c5e5c0c7e474202d37` and SHA-256
`25bfbaabd622fca54b35b71a17311b81a8c59ce21db9e8dc1223b03ecd8c99f5`.
Its bytes match the current statement object in our canonical checkout. The
statement defines `a n` as the natural-number supremum of cardinalities of
finite, pairwise-disjoint families of legal V placements. Thus proving
`a 35 ≤ 241` disproves the target, which predicts `a 35 = 242`. An additional
241-placement witness is unnecessary for that disproof.

## What the size-32 sources actually establish

The final source theorem is `VProof32.official : a 32 = 202`. The lower witness
and the upper argument are separate. The upper argument maps an arbitrary
official packing to its tiles meeting the top sixteen rows. Slot footprints
retain all five cells, including cells beyond that half-board. This allows
tiles crossing the middle line. Reflection transports the resulting universal
half-board bound to the other half; it does not assume a symmetric packing.

`PhysicalHalf.lean` proves the map from official placements to this finite
model, including anchor/orientation injectivity and equality of the projected
hole sets. `HoleTokens.lean`, `LocalRows.lean`, and `Paired.lean` interpret three
types of input clause: coverage, physical conflicts, and binary digits of
temporary hole names. `SATBridge.lean` checks every selected input against one
of these proved physical clauses before using its refutation.

`SparseRup.lean` contains the relevant generic proof checker. To validate a
new clause, it falsifies that clause and propagates along its supplied positive
hint list. Every referenced clause index must be strictly smaller than the new
clause's index. Each hint must leave one unblocked literal or no unblocked
literals. The soundness proof preserves the assertion that marked literals
are false under any proposed satisfying assignment. Strong induction therefore
makes all derived clauses true under such an assignment, contradicting the
final empty clause. The checker supports positive-hint RUP, not arbitrary RAT
additions. Negative LRAT hints cannot simply be passed through it.

The source uses `decide +kernel` for its concrete finite checks. The published
kernel receipt reports only `propext`, `Classical.choice`, and `Quot.sound` for
the final theorem. This audit inspected the actual source and its hashes; it
has not rerun that already-published size-32 compilation.

## New conditional size-35 modules

The adapted files are in `derived/` and preserve explicit missing-certificate
premises. They do not contain `sorry`, new axioms, or an asserted empty clause.

| Module | Content |
| --- | --- |
| `Geometry35.lean` | All 4,356 ordinary placements; injectivity; projection of arbitrary official packings; exact area counting; reduction of every packing of at least 242 tiles to a 242-tile subpacking with exactly fifteen holes; a conditional `a 35 ≤ 241` bound and exact root disproof. |
| `Sinz35.lean` | Prefix-hole counts and the seed, carry, increment, and overflow facts for an at-most-fifteen sequential counter. |
| `Encoding35.lean` | Typed cell-coverage, tile-conflict, tile/hole-conflict and Sinz clauses; a satisfying valuation obtained from every official packing with at most fifteen holes. |
| `Rup35.lean` | The generic proved RUP argument adapted to an arbitrary clause function; packed tables only for actual certificate data. |
| `CertificateBridge35.lean` | The end-to-end conditional interface from valid generated input clauses, checked RUP steps, and a final empty clause to the exact root negation. |

The native variable numbering matches the unrestricted baseline in
`source-audit/release-0937/prior_model.py`: placement IDs 1 through 4,356; hole
IDs 4,357 through 5,581; then 1,225 rows of fifteen counter variables, ending
at ID 23,956. A counter variable at row i and threshold j is interpreted as
the prefix through cell i containing at least j+1 holes. This explicitly
proves the required direction: a real packing with at most fifteen holes
gives a satisfying assignment. UNSAT therefore excludes every such packing.

Unlike the size-32 geometry, the new model covers the full board and uses the
baseline's sequential counter. It assumes no corner budgets, catalogues,
symmetry conditions, signed-stripe equations, or fixed holes. Any such
additional constraints require their own proved semantic bridge.

The new RUP database generates initial clauses from typed geometric tags.
Only derived clauses and hints need stored certificate data. The terminal
theorem retains four substantive premises: validity of every initial tag,
successful checking of every RUP step, an empty final clause, and a positive
step count. None of these finite certificate premises is filled by this audit.

## Submission-size and tactic findings

The unmodified `SATData32.lean` is 4,233,395 bytes. Direct concatenation of the
44 modules is therefore not a valid default 512-KiB submission. Current
`tools/large_proofs.txt` supports maintainer-approved exceptions up to 4,096
KiB; A214294 is not currently listed. This audit makes no checker change and
does not assume an exception will be granted.

The old format already packs numerals into a binary-access tree, but stores
the complete input database as well as derived clauses and hint data. The new
interface removes that duplication. A further total, pure Lean decoder over
packed numeric constants is legitimate: its output would still be consumed
by the proved checker, so no separate claim of decoder correctness is needed.
Whether a particular size-35 proof fits can only be measured after it exists.

For scale, the existing size-32 LRAT has 9,781 derived steps, 161,416 derived
literals and 281,646 hints. Its longest clause has 133 literals and its longest
hint list has 754 entries. The 2,299,131-byte text file compresses to 468,688
bytes with LZMA before a source-safe numeric representation. A delta-varint
experiment gives 769,856 bytes, or 486,828 after LZMA; hex source would nearly
double that. These measurements are not a size-35 bound or a decoder proof.

The tempting `bv_decide` alternative does not solve the axiom requirement.
In the actual pinned Lean 4.33.1 source,
`Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean` unconditionally invokes
`nativeEqTrue` in `LratCert.toReflectionProof`. Its own documentation states
that the compiled check adds an axiom. `bv_check` uses the same path and also
requires a quoted filename, which the project lint forbids. No `+kernel`
alternative appears in that prover. There is no pinned Mathlib module named
`Mathlib.Tactic.BVDecide`; the tactic is part of core Lean.

Flattening otherwise requires removing local helper imports and diagnostic
`#print` commands, retaining the official target import, and putting permitted
resource options on individual declarations with `in`. No custom elaborator,
metaprogram, IO, native computation axiom or changed checker is part of this
plan.

## Build status and runtime ownership

The first exact prerequisite compilation timed out at 180 seconds. A bounded
instrumented retry timed out at 480 seconds, without a Lean diagnostic or an
output object. A subsequent normal-wrapper one-line Mathlib import exited 75
at the lock gate. A nonblocking probe found the private runtime lock free but
the shared cache lock unavailable for a shared reader. No lock was bypassed,
and no shared dependency was modified. Consequently the new helpers were not
yet described as kernel checked at this checkpoint.

`compile_helpers.py` resumes meaningful checking when the shared runtime is
available. It matches the original archive's single-threaded compiler command
and keeps the timeout inside the owned sandbox, so the lock-holding parent
remains alive until its Lean child stops. Source hashes, exit statuses, logs
and any successful object hashes are written to
`verification/helper-build.json`. The complete size-32 replay is not invoked.

### Alternative runtime audit

The installed runtime at
`/workspace/scratch/9b970b7031c0/lean-runtime` advertises the same Lean 4.33.1
release. Both its `formal` and `formal-v2` checkouts have actual Git HEAD
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and both manifests specify the
expected Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and the same nine
package pins. Its updated, explicit cache protocol uses a private directory
view of hardlinked immutable compiled artifacts, read-only bind mounts, and
pre/post metadata guards over 130,468 files. The update explicitly replaces
its earlier reliance on the original peer lock; this audit did not alter that
protocol or installation.

A nonblocking shared-lock probe acquired its existing `runtime.lock` but
could not acquire its existing `runtime-v2.lock`. It released the first lock
and stopped with exit 75, before executing the guard, a version command, or
the compiler. No repeated waiting or lock bypass was attempted. The result
is a compatible advertised alternative, not an available or freshly verified
compiler slot. `verification/alternative-runtime-audit.json` records the
inspected source hashes, package manifests, original version receipt, lock
observation, and the exact unchecked status of every new helper source.
