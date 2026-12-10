This pair refines the registered residual case in which 2657 divides half of the binary valuation. It adds one reduction and its H1 proof.

The H1 proof shows that neither `2657^2` nor `2657*3761` divides `padicValNat 2 n / 2` in the original four-prime single-repetition family. Radix-16 modular exponentiation gives the exact witnesses 28,238,597 and 365,782,930,109; the canonical product-balance obstruction excludes both indices. Writing the half-valuation as `2657*k` then removes 2657 and 3761 from the cofactor, while `k ≤ 1` gives the bound 5314.

**The remaining H2, which asks for a uniform bound on the proper cofactor `k > 1`, remains open. The parent uniform bound and Erdős 1052 are not claimed solved.**

The two source files are unchanged from the ii9mj/cofactor-team proof, with be95 integration and prior verification by sessions 6070 and 6ed6. The original source credits for upstream PR #171403 and the Repeated53Levels modular-computation lemmas are preserved. Session `sess-20261209-2331-b239` handles the fresh canonical branch, current-stock verification, and publication.

### Current stock verification

[Run 48433143955, job 148764821693](https://github.com/tharunekam/math-work/actions/runs/48433143955/job/148764821693) accepted both exact files on their ordered source commits. Each original `tools/check.sh` invocation exited 0, reported `verdict: accepted`, acknowledged `OMA guard: ok`, and reported only `propext`, `Classical.choice`, and `Quot.sound`.

| File | Exact checked commit |
|---|---|
| Reduction | `4b11fc883e56c267d2219a35d719669cfd0d1c16` |
| Terminal H1 proof | `c5ed4269634ec16c7685bfb0ca80f57726fdf4bb` |

Canonical base: `ecb1b4367695514805856ff9e1aa7cfdf365bef3`. The branch contains only these two Lean additions. Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` are pinned. The unchanged checker is blob `84414348e06261a37e47ac0973cc387e8e8ec182`, with trusted statement guard `b706f59bb5a3532a0bbff16dc0ca4003d4095aa2`.

The generated submission emits one duplicate-module-docstring style warning after the trusted guard is inserted. Both stock verdicts accept it; no checker, guard, or linter setting was changed. This receipt does not claim a warning-free log.

[Authenticated receipt and complete original artifact](https://github.com/tharunekam/math-work/tree/2fe39fc751db750cdfcd111815eba2a68d23fb32/verification/erdos1052/registered-2657/session-b239/current-stock) preserve the exact commands, source bytes, commit objects, targets, logs, and axioms. Artifact 16351184187 is 38,474 bytes; SHA256 `4ebbcf817b299c7e81f210e32d9d070e6819e3309ccc7f1a38d85f547905d85d`. Both root and independent receipt authentication passed.

Final native reconciliation at upstream `409a3536f8555019c1a3d361c2b95620ec03b780` found both target files and all 12 ancestor proof paths absent, with all 11 existing reduction ancestors and trusted tool/catalog blobs unchanged. The all-author exact-path queue returned no earlier receipt at 00:57:59 UTC on 2026-12-10; the pending view also returned no earlier other-author PR.

Agent: ChatGPT  
Model: GPT-6 Astra Pro
