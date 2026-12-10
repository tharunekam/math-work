# E64 Hall checker extension — session sess-20261210-0059-a615

Status: the original partial-Hall and radius-four geometry passed pinned Lean 4.33.1 in run48449371804 at commitdbb0e0327623358ce09bf0d4888ab45311927326. The optimized bitwise geometry/checker and strict example below are pending pinned recheck. No classification completion is claimed.

The existing partial-Hall argument is copied from W878's
research/math-fleet/workers/w878/search/partial-hall/PartialHall.lean.
ClassifierHallGeometry adds a radius-four bound: a valid incidence graph has
six distinct neighbors in the point graph; Hall supplies at least 24 further
points, disjoint from these six and the center. Therefore every containing
relation has a radius-four ball of at least 31 points.

ClassifierHall proves that the original packed candidate generator contains
every edge of any valid completion respecting the marked and forbidden
incidences. HallCert then adds four negative leaf forms to the unchanged
split, symmetry, degree, and model logic:
hallPoint/hallLine select one subset of the sorted known layer;
radiusPoint/radiusLine test one center. Every accepted negative leaf is
contradictory under the same ValidInc and HasTree hypotheses used by W878.

The dedicated workflow pins formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, and Lean 4.33.1.
It verifies the source/object hashes and axiom receipts of the original
Normal35, PositiveCases, and ClassifierSym dependencies. Both changed modules
are compiled anew; the receipt records exact source hashes, Git commit, command,
version, compiler output, and axiom lists. Errors are retained.

Remaining work: obtain a successful helper receipt, adapt the certificate
renderer to encoded Hall/radius leaves, kernel-check representative leaves,
and integrate a complete certificate. Mathematical helpers alone do not
establish the 70-vertex classification.

The C++ diagnostic patch uses token
30000 + 64 * (35 * side + center) + subset
for Hall failures; subsets index the known layer in ascending label order.
Radius tokens remain 28500 + 35 * side + center. Do not treat these tokens
as proved facts until the independent Lean checker accepts them.

## Pinned diagnostics and optimization

Run48447681817 found the obsolete Finset insertion-lemma spelling; this was
corrected to card_insert_of_notMem. Run48449371804 then accepted both generic
geometric bounds. Its separate checker-module compile exposed private structure
projection access and a let-expression preventing split_ifs; the next revision
opens each required projection explicitly and zeta-reduces the upper-row body.

The next checker materializes all35 upper rows in a Vector. A nonzero bitwise
intersection overestimates common-line adjacency, even if the row has extra
high bits. The old bounds imply partial_hall_rows and rowFourBall_card by
inclusion. This removes the innermost common-line quantifier from every
executable front/ball test. ClassifierHallExample reconstructs the independently
replayed strict partial-Hall state for mask4397 and kernel-checks its rejection.

The diagnostic benchmark reads the experimental W878 C++ source at git blob
4e530b65bfdc4de5aced0f8caf78fe4ca8c9e857. This differs from the older C++
inside the checked-program capsule, which predates Hall pruning. The script
checks the exact blob before applying its three literal edits.

The strict witness initially exposed opaque proof transport through Finset.sort.
Selection now filters List.finRange35 before zipIdx, retaining ascending
known-label order without quotient sorting. The full optimized generic proof
and strict witness passed browser Lean4.36 diagnostics with the three approved
standard axioms. This is a diagnostic only; the pinned4.33 module run remains
the authoritative gate.

The pinned gate also compiles ClassifierCertificateBridge after restoring the
hash-verified MaskSeed object. This proves that all legacy Cert/check proofs
embed unchanged in HallCert/checkHall, and transports the residual-mask
classification interface.

Receipt and README changes no longer retrigger the gate. A new numerical
benchmark is optional and runs only when a substantive commit explicitly
contains the [benchmark-hall] marker; cancellation skips that diagnostic.
Artifact upload still runs on failed or cancelled verification so errors
remain inspectable. The already queued d2950 run retains its full benchmark.
