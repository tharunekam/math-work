# MO121687 formalization status — 2026-12-03 10:45 UTC

The complete mathematical proof is preserved in uniform/UNIFIED_PROOF_MAP.md
and the exact computational records. The current task is a connected exact-root
Lean proof. There is no full-root official checker acceptance, canonical
solution PR, or upstream merge for this problem yet. This problem has no prize.

## Checked general proof

The polynomial proof now includes the elementary expansion, hypergeometric
component merge, partial and full iteration, the three-level terminal shape,
and the exact rounded-mixture H2 interface. The full balanced Muirhead H1 and
original-problem reduction are checked. The exact guarded root is derived in
RemainingCases from precisely stated remaining endpoint/grid obligations.
The earlier rothsA H1 report is credited; its code was unavailable, so this
implementation is independent.

The contraction files prove all q=1 cases and all q=0 top groups g>=40.
DenseDouble/DenseMoments/DenseComplete cover the dense q=0 branch, using
checked finite scalar bounds. SmallFour supplies the complete dimension-4
endpoint, with a matching successful standalone receipt.

The exact factorial cache CertifiedChoose is now checked and uses only
47,599 source bytes. The earlier large direct binomial table exhausted
memory and is not used. No native_decide or new axiom is permitted.

## Finite endpoint work

For all n5..39, every needed top merge g<=n-2 is valid. Averaging stops at
A=(a,b,c,...,c). An independently audited exact computation verifies every
coefficient after a=y0, b=y0+y1, c=y0+y1+y2: 40,250 coefficients for n5..39
(40,278 when including the separate three-level n4 specialization).

CoefficientKernel and ThreeCoefficients are kernel checked, including exact
coefficient formulas and homogeneous-degree completeness. ThreeCertificate
connects an executable arithmetic check to coefficientwise positivity; its
latest source correction is queued for recheck. EndpointRepresentation is
checked and identifies the finite monomial weights with the rounded mixture.
Contraction owns the final scale/relabel bridge to the exact endpoint type.

root-lean/generate_three.py emits the exact data and 1,505 per-exponent rows,
plus independently kernel-checkable representation weights, for n5..39.
Generated files are NOT yet successful receipts. All individual successful
checks must match the exact source hash.

## Remaining grids

The compressed finite reference witness covers 410,254 actual triples using
499 reference records and 9,609 fixed-k interval assignments. Independent
reverse-DP, support-extension, endpoint likelihood, and exhaustive coverage
checks passed. Generic Lean interval/grid soundness is proved. Typed numeric
coverage and numeric reference checks are still being completed.

The full g39 direct reflection exceeded memory, so numeric grid checks are
being split into local Bellman rows. A stronger analytic moderate-g argument
is also being formalized; it may eliminate the largest reference grids, but
is not relied on until its exact proof passes. Infinite references g2..11
already have successful kernel checks; the remaining range is assigned to
the contraction agent.

## Coordination and resource boundaries

All w09 Lean wrappers use the same private exclusive lock followed by the
existing shared dependency-cache lock. No peer cache or lock is changed.
Current wall time includes repeated shared/private lock contention.
The public problem lead claim and fleet w09 lease are active. Work is split
among algebra/finite-coverage, grid reflection, analytic contractions/endpoint
bridge, and root coefficient certificates; no duplicate fleet target is taken.

## Required finish

Finish the remaining numeric and analytic obligations, assemble the exact
all-n guarded root, inspect matching bytes and standard-only axiom output,
then run the unchanged official checker. Refresh canonical main and existing
PRs before a clean [batch] submission to lefttosolve2/open-math-agents:main.
Record completion only upon confirmed upstream merge. Mathematical or module
proof completion alone does not satisfy the user’s acceptance criterion.
