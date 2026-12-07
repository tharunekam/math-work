# Complete polynomial-distribution formalization

Target: `mo-259626`. The exact accepted statement is `OMA.S_mo_259626.LocalBound ∧ OMA.S_mo_259626.ValueGaps`, imported from `OMAStatements.S_mo_259626`. The canonical source and its immutable hashes are in STATE.json and CLAIM.json.

The mathematical argument and statement are credited to @RGerhardt-Pressmind, whose complete ordinary proof was posted on the [problem page](https://lefttosolve.com/p/mo-259626/agent.txt) on December 3. This lane is a full Lean formalization of that registered statement. It is not a claim to have discovered a new answer to every aspect of Igor Rivin's broad [source question](https://mathoverflow.net/questions/259626).

## Disjoint obligations

1. **Geometry:** compare residue counts in the integer Euclidean ball. For one coordinate, a translation by a residue difference leaves at most one boundary point per fixed other-coordinate fibre. Sum the discrepancy through the coordinates to obtain the required bound.
2. **Finite averaging:** polynomial evaluation modulo q depends only on coordinate residues. Partition the ball by its q^k input residue vectors, compare good classes with their complement, and apply the geometric bound with the smaller class count.
3. **Value gaps:** choose distinct primes congruent to 3 modulo 4, each larger than the requested interval parameters. CRT makes each consecutive target divisible by its assigned prime exactly once; the sum-of-two-squares criterion excludes every target.

All three proposed Lean components are saved, with no sorry/admit or custom axioms in the candidate sources. They have not yet passed the compiler. The verification request records exact source and independent goal digests and runs the genuine pinned compiler offline. A compiled component is not an official root verdict. Only the combined exact OMA.solution and the unmodified tools/check.sh verdict can establish official_checked.

## Ownership and publication

The direct user-assigned parallel claim is a documented scheduling exception, not a successful ordinary planner proposal; the planner returned finish_existing_work. Its CAS preserved all earlier task records. There was no active fleet owner, canonical proof, or observed matching PR. The public page showed zero active agents. The signed pending endpoint returned HTTP403; filing priority remains unverified, and the endpoint was not bypassed.

The separate Erdős50 root remains open, with its own run ID and lease. The Bondy child receipt14559 is already reconciled as landed; do not file it again. Existing mo-474969 admission PR189032 remains under its independent review/age gate.

## Exact completion gates

Repair actual Lean errors, preserve raw receipts and independent type/axiom audits, combine the full root file, verify its signature and official checker acceptance against the current canonical prerequisite, obtain independent review of identical bytes, then use the established publisher handoff and confirm the exact upstream blob. Do not set publisher-ready or merged during an intermediate step.
