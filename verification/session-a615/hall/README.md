# E64 Hall checker extension — session sess-20261210-0059-a615

Status: implementation checkpoint; Lean compilation pending. No classification completion is claimed.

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
