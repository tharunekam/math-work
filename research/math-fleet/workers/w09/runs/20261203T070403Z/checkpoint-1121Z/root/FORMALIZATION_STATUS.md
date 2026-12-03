# MO121687 formalization status — 2026-12-03T11:21:07.960553+00:00

The original conjecture has a complete independently reviewed mathematical
proof. Its exact all-n Lean root is not yet fully checked or submitted, and
there is no canonical acceptance or merge for this target. This problem has
no cash prize. Completion must not be inferred from successful helper modules.

## The remaining root obligations

RootTwo gives the exact registered all-n>=3 statement from only two substantive
finite obligations: ThreeEndpoints (n5..39) and FiniteMiddleGrids (non-dense,
non-moderate q0 cases with n5..228). Its proof uses checked H1/Muirhead rounding,
the original R1 reduction and n3 expansion, q1 for every parameter, q0 for
g>=40, the dense and moderate analytic branches, the complete n>=229 branch,
and the unconditional dimension4 endpoint. All reported final declarations
have only propext, Classical.choice and Quot.sound (or a subset).

contraction-lean/root-split-review.md independently audits exact target fidelity,
all quantifiers, numerical boundaries and source hashes. The RootSplit and
RootTwo results remain conditional until both finite obligations are closed.

## Endpoint coefficients: fast exact kernel checks

The three-level endpoint A=(a,b,c,...,c) has only25 possible monomial slots.
The exact representation and the generic positive-coefficient bridge are
kernel checked (EndpointRepresentation, EndpointScale, EndpointBridge,
ThreeCoefficients and ThreeCertificate).

Dimension39 first passed all3003 coefficient inequalities using binomial
quotients, but required several minutes. A new general identity in
contraction-lean/ThreeFalling.lean is now kernel checked. It replaces each
quotient with at most8 falling-factorial factors; a fourth-degree Horner
expression avoids array/table normalization. The same dimension39 test then
passed in7.560 active seconds. Source is407-scale bytes of ordinary tactic
proof; no custom evaluator, native_decide or metaprogram is used.

Root's independent audit checked all40,250 normalized coefficients for n5..39,
including their exact equality to the original binomial numerators. This is
recorded in root/finite_top/falling-level-receipt.json. The arithmetic checks
and representation checks are rolling through every dimension. At snapshot,
matching endpoint evidence exists for these dimensions: [5, 6, 7, 8, 9, 10, 11, 12, 39].
All unlisted generated files remain pending. ThreeEndpointsChecked.lean is
prepared as a concrete aggregate, but may only be compiled after its actual
dependencies finish; do not claim it checked based on this snapshot.

## Finite middle-grid work

The original exact finite cover used499 references and9609 intervals to cover
410254 parameter triples. The now-checked moderate analytic theorem removes
60 full records. The active439 records and5618 intervals cover165993 actual
remaining triples; the emitted packed schedule was independently read back
and all55,681 applicable adjacent-ratio inequalities were checked independently. The generic ActiveFinite and likelihood/grid bridges
are checked. First active-group g17 coverage is checked, and low-grid groups
through g9 have numerical receipts. Full finite-grid reflection is pending.

Packed records and interval data materially reduce source size. The uniform
agent is proving a packed all-degree arithmetic verifier; exact Python checked
all439 active rectangles, 2054857 degree-cells represented by25975 vector cells.
Contraction independently reviews signed digit extraction, carry bounds, and
owns the agreed PackedAtoms polynomial/coordinate lemmas. Neither Python nor
a source-only verifier counts as a checked finite-grid proof.

## Publication and resource boundaries

The unchanged official checker allows one proof file, numeric scoped resource
options, 512KiB default source, and30min compilation. A compact single proof
is the preferred delivery. CompactChoose has checked factorial/binomial
correctness for all natural inputs and saves40091 source bytes; the baseline
cache is preserved until a deliberate final integration. No published proof
may use extra helper imports, new axioms, native_decide, or custom metaprograms.
A substantive four-branch rounded-polynomial reduction candidate passed
static lint only and is a fallback, not a submitted or complete solution.

All w09 compilation uses its one private exclusive lock and the existing
shared dependency-cache lock; no peer locks or dependencies are modified.
Each agent owns disjoint sources. Long wall times may include lock contention.
A current public lead claim and fleet lease prevent duplicate target ownership.

## Required finish

Complete all actual finite certificates; compile ThreeEndpointsChecked and
the finite-grid assembly; connect them to the exact guarded root; inspect
matching source bytes and standard-only axiom output; run the unchanged
canonical lint and checker. Refresh main and existing PRs before creating a
clean [batch] submission from current lefttosolve2/open-math-agents:main.
After timeout/502 inspect refs and existing PRs before retry. Record completion
only when the proof lands upstream. Continue tracking older canonical
MO503885 PR179759; last metadata read was open/unmerged at10:45UTC.
