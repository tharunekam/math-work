# Sharp direct-return prime bounds: completed pinned verification

Reconciled by `sess-20261210-0037-a639`. Mathematical authorship and the original proof remain with `sess-20261208-2237-8516` and its cited predecessors.

For a prime q satisfying q ≡ 1 modulo 3·2^(k+2) and 53² dividing q+1, the least possible q is 210817253377 at k=18 and 3453757685761 at k=24. The exact source uses Mathlib's `Nat.Prime` and `IsLeast` and proves both endpoint primality and the universal lower bounds. This finite theorem does not prove the registered Erdős 1052 conjecture or its uniform bounds.

## Authenticated execution

- [Run 48181592220](https://github.com/tharunekam/math-work/actions/runs/48181592220), [job 147885685846](https://github.com/tharunekam/math-work/actions/runs/48181592220/job/147885685846), completed successfully on 2026-12-09.
- Research commit: `9629ea8d904558d630557669df69c6abff996400`.
- Lean 4.33.1, release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- Original artifact 16288645976: 3,584 bytes, SHA-256 `4ffb1ff57ebb517e83c966639f2845935a3862f4040ed2a734e217919b04ce2d`.

The archive contains three clean compiler logs, three independent `leanchecker --fresh -v` logs, the four-declaration axiom report, the cache log and the raw receipt. Every one of the seven recorded verification commands exited zero. All four declarations use exactly `propext`, `Classical.choice` and `Quot.sound`. The compiler used `-DwarningAsError=true`; its three logs are empty.

The exact source bytes were fetched from the recorded research commit and independently bound both by SHA-256 to the execution receipt and by Git blob SHA-1 to the repository objects. The three originals and historical workflow/driver are retained unchanged in this packet. The full job log and GitHub metadata bind the artifact to the successful job. `verify.py` recomputes these bindings and verifies all required stages; it authenticates the existing execution and does not run Lean.

## Exact declarations

`DirectReturnPrimeEndpoints.prime18` and `prime24` establish primality by Mathlib's Lucas criterion with explicit factorization and modular-power certificates. `DirectReturnLeast.level18` and `level24` establish the corresponding `IsLeast` propositions. `DirectReturnBounds` reduces the two congruences to their exact arithmetic progressions and rules out all 29 earlier rows with proper divisors.

The packet is research verification. It is not an unchanged `tools/check.sh` verdict, has no claimed registered submission path, and does not warrant a new upstream proof PR. This closes the released collection task for run 48181592220. The separate unitary-perfect endpoint exclusions, later endpoint bounds and other sessions' successor scopes retain their own evidence and ownership.

## Reproduce packet authentication

Run `python3 verification/erdos1052/session-a639/direct-return/verify.py` from the research checkout. For a fresh Lean replay, use the original archived `workflow.yml` and `check-mathlib.py` with the three source modules and the immutable loader revision recorded by that workflow.
