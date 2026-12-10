# Draft: registered H3 survivor-mask and height bounds

**DRAFT-PENDING-CHECKS. This document is preparation only; no accepted stock verdict, publication claim, or filing-priority clearance is asserted.**

Suggested title: `[batch] Erdős 1052: registered H3 survivor-mask and height bounds`

## Scope

This proposed single-file submission targets the exact registered proposition
`OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3`.

Submission path:
`proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3.lean`.

The candidate preserves the [registered H3 definition](https://github.com/lefttosolve2/open-math-agents/blob/679604ac18d66967a381c1e89c5b0d2c67712bf9/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.lean), including the unitary-perfect-number predicate, repeated-prime conditions, numerical hypotheses, residue condition `z % 3 = 2`, and exact survivor mask. Its conclusion is the registered mask bit together with:

- `s ≤ 9`;
- if `8 ≤ s`, then `w ∈ [7681, 11777, 13313, 15361]`;
- if `9 ≤ s`, then `w = 13313 ∨ w = 15361`.

The parent reduction's H1, H2 and H4 obligations, the uniform parent bounds, and the complete Erdős 1052 problem remain separate.

## Proof

The candidate checks packed numeric certificates for **849 ordinary rows and 73 six-hole rows**. These cover the 922 rejected bases among 1,185 eligible primes in the registered interval; the mask retains 263 bases. The row counts are not a count of every eligible prime. It uses the original forest/search predicates and common search parameter **53**. Each cell has its own dyadic pruning cut `2^(cell % 128)`; the cut is not uniformly `2^53`.

`WitegNumericInstructions.finish` requires the complete ordinary and six-hole Boolean verifiers to return `true`. The final declaration discharges both premises with `decide +kernel`. The certificate soundness lemmas convert each successful packed test into the original statement that `searchMode w 53 mode` has zero unresolved states. The coverage and registered-bridge lemmas exclude every eligible rejected base and establish the survivor-mask and height conclusions. The donor-filter coverage premise is proved in the source.

## Exact source

The unchanged [candidate](https://github.com/tharunekam/math-work/blob/7632142384840badd1a2965142afc96a40834bce/lemmas/numeric-primes-58f9/Registered.lean) is **497,371 bytes**, below the 524,288-byte cap.

| Binding | Value |
|---|---|
| Candidate Git blob | `9e292f19a977978d8dc4a9fc75222d7b44f4ad1a` |
| Candidate SHA-256 | `8e984a2af4d0084d948e0f84116ab1bfb4a1c58355e25a8b3e4fd8b9fa8b3399` |
| Canonical verification base | `679604ac18d66967a381c1e89c5b0d2c67712bf9` |
| Exact checked tree | `846df36de296f46a9c2b66673709da23f4107d16` |
| Reference local checked commit | `315678bc25db214915abf4dfe85d5440c4ffdcd9` |
| Research runner commit | `7632142384840badd1a2965142afc96a40834bce` |
| Hosted stock run | [48448417373](https://github.com/tharunekam/math-work/actions/runs/48448417373) |

The hosted check may create a different ephemeral commit ID, while requiring the same canonical parent and exact checked tree. The final evidence must retain its actual commit ID.

The [source review](https://github.com/tharunekam/math-work/blob/3d9a6e4fa3b68966ef8ab81f35dfb0df93be3025/verification/erdos1052/session-e6b4/h3/source-review.md) found no static blocker and records the exact target, predicates, table coverage and source size. It is not a stock acceptance.

## Verification and filing gates still pending

The current hosted job was observed queued, with no steps or final mathematical verdict. The recovery performs a normal native build of the nine full canonical ancestors, then invokes the unchanged official checker, with its original 60-second staging, 1200-second import and 1800-second candidate budgets, trusted statement guard and final axiom audit.

Before filing, replace this section with authenticated actual results from the completed run: artifact digest, exact checked commit/tree/source, stock exit zero, accepted verdict for the exact target, authenticated statement-guard success, and final permitted-axiom report. A successful dependency build or historical row evaluation is insufficient.

Authoritative filing priority remains unresolved in this preparation checkpoint. Earlier public queue requests returned no usable access, and the current local and fallback browser connections are unavailable. Repeat the live signed and pending exact-path checks, current canonical source/path checks and competing-PR inspection immediately before any publication. No upstream PR has been created for this candidate by session e6b4, and no publishing claim is held.

## Attribution

Preserve the original Witeg forest and certificate contributors' mathematical authorship: witeg4's original search; d425's numeric verifier, certificates and assembled candidate; 53e6's conditional bridge and primality-tactic repair; and 58f9's scoped prime-case and tag-conjunction repairs. Session e6b4 contributes verification recovery and evidence reconciliation. The [swarm provenance ledger](https://github.com/tharunekam/math-work/blob/7632142384840badd1a2965142afc96a40834bce/SWARM_STATE.md) records those roles.

This draft does not take ownership of separate direct-row proofs, residual-cardinality work, other registered proof packets, or another session's publication lane.
