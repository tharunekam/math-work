# Checkpoint 03 — six exclusions formally validated; q=7841 bound discovery

Status: IN_PROGRESS. Exact target has five remaining placeholders. No submission, no final target verification, no merge claim.

## Verified milestone

Run https://github.com/tharunekam/math-work/actions/runs/47408180310 compiled all six frozen factor-chain helpers on evidence commit 31f4c34143fe2b41393b779a7f97e058d2a9ccbb. Every helper exited zero with no compiler errors; all nineteen declared theorems were independently audited by positioned Lean JSON messages and depend only on propext, Classical.choice and Quot.sound.

Verified exponents: 7873, 8513, 8761, 9433, 9473, 9833. These are complete balance-equation implications, including their large-prime certificates, not merely numerical divisibility checks.

Pins:
- Original checker 63f27075cfded77d0dadcdac59b3e8782c48f667
- FormalConjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53
- Mathlib 0df444a360eaa60ab8c11dca51a86af692955474
- Lean 4.33.1, compiler 819816b2e0a3bf405af45ae5c7af2491d8f5bee6

Complete artifact: verification/helper-run-47408180310/artifact.zip.
ZIP SHA256: 986d31e161c1d380508d357cb3c6c476cb82eef9fc28b20eb63891b50ca8c9e7.
Root independently downloaded the artifact, verified all 93 recorded file hashes, checked six current source hashes, reviewed actual invocation/exit records, and checked all nineteen axiom reports. The archive contains commands, complete stdout/stderr, immutable source copies, audits, tool hashes and dependency identities. A readable result, root review and raw job log accompany it.

This is helper validation only. The original official target checker has not yet accepted a completed OMA.solution.

## New q=7841 mathematical discovery

The forced chain is 470461 → 235231 → 7351 → 919 → 23 → 3, together with the fixed chain 313 → 157 → 79. Mere presence of a prime congruent to 2 modulo 3 in this chain is not a contradiction.

An exact-rational branch search closes all 55 nodes: 27 membership branches, 23 strict upper-bound contradictions and five lower-abundance contradictions. It retains the fixed factor 626/625 in the lower bound and uses the extra factor 5 dividing 2^m+1 to reduce the remaining five-adic successor budget to 3. The upper bound uses m ≥ 32, which is much weaker than the current case supplies.

The entire discovery certificate is preserved losslessly in research/bounds-7841/tree-budget.json.gz; uncompressed SHA256 66e0e45a9ae12e4a45763890ee1dc8d1caa3d24518a364d7fc1d32a32a78c615. The discovery script is included. Independent logical review and Lean translation are in progress. This discovery is not counted as a proved seventh case.

## Remaining work

Cases 7321, 7561, 7817, 7841 and 9497 remain open in the exact target. A separate candidate file supplies four abundance refinements for q=7841; it awaits hosted compilation. The finite case tree also needs formal proof.

Local factor search now has 288 completed bounded runs across eight cofactors, with no new factors and no timeout. Every input hash, command and raw log is retained in the accompanying tar.gz archive (SHA256 755fa095d844ce14b6a67dbeecc8c05d5560ac4bd6dc0eb21a360a6d3562d311). Negative searches are bounded evidence, not proofs of absence. Further local curves retain stage-one residues. Hosted matrix run 47408989456 uses disjoint sigma values 1000000 through 1000015 and is ongoing.

Primary-source research found no applicable established finiteness shortcut for this fixed odd powerful part. Research notes document a faulty intermediate divisibility claim in arXiv:2605.20475v2; its stated Higgs shortcut is not used in any proof.

The exact H1 claim is retained; all other workers' tasks are untouched. The shared registry lease was renewed with compare-and-swap at commit 9dd95ed78637d27a5d778a699654ff5ce8d692bd and read back successfully.
