# Independent review of reducer A

Session `sess-20261211-2010-3823`.

## Result

The unchanged reducer A passes the current static gate and matches the archived guarded acceptance. The clean candidate is `48a1e7e9eb2aaa8248de77e5e6c686e18c2c3e91`, with sole parent `2818143514ef94abf48f974b75228b5fc2d0d213` and one added Lean file.

The source at `reductions/arxiv-2609.07551.R1.H2.R1.H1.R1.lean` is exactly blob `4be7256b0682cdaeefbea0d88b8a2f8d428781d6`, SHA-256 `f1a489757f969b2d1f0caa70382fca4e2051b1f2d0fb72060123e8733fddc12f`, and 10,316 bytes. The static gate reports four hypotheses, the expected theorem, and no errors.

The archived run [48444371635](https://github.com/tharunekam/math-work/actions/runs/48444371635/job/148804025289) accepted A on December 10 with exit 0 and zero warnings. Its raw verdict names target `OMA.R_arxiv_2609_07551_R1_H2_R1.H1` and theorem `OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1.main`. I decoded the xtrace compiler-message assignment without executing it. The result exactly matches the preserved guard acknowledgment, audit nonce and named standard-axiom report.

## Inputs and eligibility

All thirteen archived trusted files match the candidate's fresh base in both Git blob and SHA-256. This includes the checker, guard, staging and audit code, all five catalog inputs, root statement and root reduction. The full Formal Conjectures revision, Lean toolchain string and all nine package pins match.

The previously absent predecessor at `reductions/arxiv-2609.07551.R1.H2.R1.lean` has landed with exact blob `c3cb7c45c37d50244c7482179b74dcf9e8eb192f`. A itself is absent from the candidate base. Its import chain uses this predecessor and Mathlib. The dependent reducer B and axial leaf are unused by A.

## Publication scope

A alone is the minimum valid addition under the precisely claimed scope. The implication retains four substantive hypotheses. It composes amplitude constancy, first-jet vanishing, local smooth-axis selection and a fixed-vector conclusion. This acceptance alone does not close the original midpoint-rigidity problem.

The batch mechanism can check A before its three direct H1/H2/H3 proofs, because proofs run after accepted reductions. Each additional proof remains a separate target requiring its own exact source, verification, ownership and filing review. The three direct proofs are outside this A-only audit. A later reduction depending on A cannot use it within the same reduction-check phase.

Original mathematical attribution to JD Jones and the W100 catalog adaptation is preserved verbatim.

## Remaining verification

The user explicitly requested a fresh Lean check on the clean submission branch. The parent is preparing that run. The archived acceptance and unchanged-input comparison support it, and the fresh result remains required before publication.

The installed compiler binary was not reauthenticated in this audit. The hosted verifier should authenticate its release and pins. This reviewer ran the static linter and inspected existing proof receipts. No Lean rerun or remote mutation was performed.

The main records are `input-delta.json`, `candidate-lint.json` and `acceptance-review.json`. The latter contains hashes for the raw archive files and local source snapshots.

