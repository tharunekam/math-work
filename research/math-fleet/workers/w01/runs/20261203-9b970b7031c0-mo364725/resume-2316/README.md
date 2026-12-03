# Resumed w01 research, December 3, 2026

The original MO364725 question remains open. This checkpoint records an exclusive renewed claim, restored Lean execution, two new independently reviewed ordinary results, and precise reconciliation of the three existing signed submissions.

## New mathematics

`dense-geometry/THREE-EXCEPTIONS.md` extends the actual noncoherent-component elimination theorem to three exceptional branch triangles at each stage, including arbitrary original link overlap. The author classification and an independent enumeration using a fixed quadrilateral agree. The independent check covers all 6,545 triples on seven vertices and finds the same unique offending tetrahedron geometry. The proof roots the signed incidence tree at that tetrahedron to remove the obstruction. The elimination-order and noncoherence hypotheses remain necessary assumptions of this result. It is ordinary mathematics, not a full Lean proof of the original question.

`signed-basis/TENSOR-OBSTRUCTION.md` gives an explicit 16-by-32 integer matrix whose columns generate the whole lattice and whose integral kernel has a basis of signed minimal circuits with bounded partial sums, yet no 16 columns form an integral unit basis. Independent explicit splitting identities verify exactness, and incompatible rank bounds modulo two and three exclude a unit basis. This closes an abstract proposed route. Repeated ridge intersections prevent this matrix from being a literal simplicial boundary, so it is not a counterexample to the original problem. Lean formalization and geometric realization research continue separately.

## Reproduced formal result

The frozen `general-phase3/gluing/Gluing.lean` and its exact archived prerequisites compiled again with Lean 4.33.1, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. All five audited theorems have only propext, Classical.choice and Quot.sound. The private build did not modify the shared compiler or packages. `lean-validation` contains the commands, byte guards, full log and receipt. This reproduces earlier gluing lemmas; it is not an official full-parent submission check.

## Ownership and publication

The current foreground is w01-20261203-2316-resume, worker generation19, original target generation4. Claim commit1dbe3f1785fd2f2d6892f456bb85720d240c80e1 and public PLAN1157722 establish the lane. The fresh desk returned lead with zero other workers. Current CONTROL takes precedence over any times in this checkpoint. Scheduled continuation stays read-only while the live foreground owns the fence.

Existing sole signed receipts11384 (A187142 finite leaf),12098 (MO R1 reduction),12304 (MO R2 reduction) were still queued at23:17:17UTC with matching exact hashes. Their paths were absent from canonical b87ab6031df2ff47789d70a5f47be963818bfe2d. The normal upstream batch-pr workflow processes the signed receipts; no target-specific blocker was reported. Do not resend. Completion requires the canonical file blob and trusted matching Receipt trailer, in addition to the landed state. Neither central math-work merge nor queue intake counts as canonical acceptance.
