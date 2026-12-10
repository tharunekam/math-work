## What this adds

This batch publishes two registered Erdős 1052 reductions together with proofs of their first children. Each reduction isolates a proved structural step and retains its remaining uniform bound or finiteness requirement as H2.

- **R4.H2 support catalogue:** replaces the residual-support existential with a recursive finite enumeration and proves its exact membership theorem for every slot bound, positive coefficient, and lower bound at least 3. The proof uses ordinary `Nat.Prime`, increasing supports, exact successor division, and includes the empty support. The reduction preserves the parent's original support and exponent filters. Its H2 still asks for finiteness of the filtered exponents.
- **Level-18 sieve:** proves the 23 listed cofactor exclusions and the prime family `q = 524288 * d + 1`, `q % 53 = 2`, `9 ∣ q + 1`, under the registered unitary-perfect and repeated-prime hypotheses. The reduction retains the original least-prime bound as H2 with the proved sieve available.

Both H2 goals remain open. The batch therefore leaves both original parent goals and Erdős 1052 open.

## Exact files

1. `reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.H2.R1.lean`
2. `proofs/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.H2.R1.H1.lean`
3. `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.lean`
4. `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.lean`

The [candidate commit](https://github.com/tharunekam/open-math-agents/commit/d43f4054bf8db0b9d1b1b1cc7b536fe490d92e39) adds exactly these four files to upstream base `fbcab554a2848f0ec29798925939c1b001cad3b1`.

## Provenance

All four original Git blobs and SHA256 values are preserved. The sources retain their credits to @tharunekam, @rudyschnare-tech, @lettucrisp and the other parent contributors, including W154's `Repeated53Levels` certificate arithmetic from blob `62df27658fd5c07e046fa9f7d20d6fa6e48c7708`.

The same source blobs appeared in the earlier [catalogue replay](https://github.com/tharunekam/math-work/actions/runs/48229931239) and [level-18 replay](https://github.com/tharunekam/math-work/actions/runs/48229237052). Those historical results are separate from the current acceptance receipts below.

## Validation

All four current official lints pass. A clean checkout at the exact candidate HEAD passes source, ancestor, checker, guard and dependency integrity checks. Independent review also checked the 66 Lucas certificates, 23 exclusion rows and catalogue boundary cases.

The current stock replay uses unmodified `tools/check.sh`, its exact-target guard and nonce-bound axiom audit, with Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean 4.33.1.

| File | Current official accepted verdict |
|---|---|
| 1 — catalogue reduction | **PENDING:** `STOCK_VERDICT_1` |
| 2 — catalogue H1 proof | **PENDING:** `STOCK_VERDICT_2` |
| 3 — level-18 reduction | **PENDING:** `STOCK_VERDICT_3` |
| 4 — level-18 H1 proof | **PENDING:** `STOCK_VERDICT_4` |

<!-- Replace all four PENDING entries with exact accepted-verdict links and record the observed axiom reports before publication. -->
