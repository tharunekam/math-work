# General search integration: independent soundness review

## Judgment

The reviewed general symmetry and search integration are sound under their
recorded prerequisite core/component justifications. No soundness correction
was required. The review is read-only and starts no solver. Its finite checks
and the exact inspected runtime prefix are recorded in
`general-search-integration-review.json`.

## General D4 semantics

The extension transports the actual cell of every one of the 1,225 hole
variables; the full hole set and quadrant of all 2,648 two- and three-hole
catalog flags; and the quadrant and threshold index of the 64 stored quadrant
count bits. Together with 756 tile variables this gives 4,693 semantic variables.
The extension preserves signs and checks all group compositions. It leaves
coverage, cross-count, total-count, and adder variables unmapped and rejected.

Independent centered-matrix reconstruction checks every extended map. This is
a semantic action on physical packings, not a syntactic symmetry of the NW
normalized master. Every transported premise used by this search is valid
for physical packings independent of that normalization.

## Importing the old local three-hole clauses

The old interface IDs are translated by tile identity, actual cross-hole cell,
and original catalog index within the appropriate quadrant. A clause whose
proof requires exactly three holes in q receives the explicit guard

`NOT quadrant_ge3[q] OR quadrant_ge4[q]`.

This guard is false exactly when q has three holes. It is inserted **before**
computing the D4 orbit, so both the old clause and its required local budget
are transported together. All merged/deduplicated images therefore contain
the guard for the transformed quadrant. Pattern-free old oracle cores still
receive the guard; omission of a flag from a core does not remove the oracle's
three-hole catalog premise.

The review pins all four seed inputs to their exact run-manifest hashes,
checks all 4,115 imported parent records, verifies local flag ownership,
and reproduces the 27,168 distinct guarded D4 seed clauses. Existing old core
UNSAT results remain dependencies; this review does not rerun those solvers.
Saved lifting records are replayed as explicit resolution chains against the
old base CNF, independently checking the physical blocker of each eliminated
positive tile literal.

## The OTHER39 case restriction

The exclusion is the disjunction, over all four quadrants, of
`NOT ge3[q] OR ge4[q]`. It excludes precisely the case in which all four
quadrant counts are three. Since the master has exactly fifteen holes, that
excluded case has three cross holes and is C3333X3.

Independent enumeration of the checked numerical bounds gives 207 directed
budgets and 40 D4 orbits. Imposing NW<=3 and excluding all-q=3 retains a
representative of each of the other 39 orbits. Thus this search does not cover
the scout's C3333X3 case and cannot alone establish a full size-35 refutation.

## Compressing a hole context

Write the original valid clause as `R OR L`, where L contains its q-hole
literals. The active call supplies a clause falsified by the current checked
assignment, so every literal of L is false for the actual hole set H.

If the selected exact-pattern flag is f, the base semantics imply that f fixes
every q-hole bit: all listed holes are true, and the exact upper bound excludes
all others. Therefore f implies every literal of L is false. The consequence
`NOT f OR R` is valid.

Without a selected catalog flag, let H contain k actual hole cells. The
conjunction of all k positive hole literals and `NOT quadrant_ge(k+1)` fixes
the complete hole set to H: it contains those k distinct cells and has at most
k cells. Hence all literals of L are false under this conjunction. Its
negation, disjoined with R, is exactly the generated clause:

`quadrant_ge(k+1) OR (OR NOT h for h in H) OR R`.

This uses the full actual hole set, not merely the holes mentioned in the
core. The original uncompressed clause remains in the master. The cardinality
argument is budget-independent and transports under D4 with the same q index.

The compression helper itself does not assert that its input clause is false
under the supplied assignment. This is an API precondition, and the sole
current caller meets it: `BlockerLifter.lift` explicitly checks the final
clause's falsification before returning it. Runtime-prefix checks independently
verify the precondition again for every recorded compression. A future caller
must retain this precondition.

## Generic blocker lifting

Only negative assumptions on interface tile variables are replaced. A negative
assumption on a hole, or any other non-tile variable, is retained. Replacing a
positive learned tile literal v with a negative blocker literal is justified
by a recorded physical conflict clause `NOT v OR NOT blocker`, either already
present or derived through the two coverage/hole clauses. The review replays
each recorded resolution and checks its actual conflict cell.

When a model exposes `cross_holes`, the generic helper uses only those holes
as possible new blockers. This is sufficient for its complete checked
interface assignments: every interface tile meets the cross; at any such cell,
an absent tile conflicts with the selected covering tile or with the genuine
cross hole. Additional quadrant-hole blockers might offer different lifting
choices, but their omission does not invalidate the current method.

## Search outcomes and limits

The loop adds exact-arbitrary-hole core clauses only after the independent
oracle replay reports UNSAT. UNKNOWN does not justify a cut. If all four
quadrants return SAT, full physical composition is checked before reporting
a 242-tile finite witness. A master UNSAT report is labelled OTHER39 and still
requires proof certificates, the semantic bridge, and the separate C3333 case.

This review does not certify new UNSAT results, run another master, or claim
that the full conjecture has been solved.
