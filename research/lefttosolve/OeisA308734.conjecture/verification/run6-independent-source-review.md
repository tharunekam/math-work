# Independent source and checker review — A308734 auxiliary results

Reviewer: root integrator, distinct from the Lean source author and the mathematical construction author. This review concerns the exact four modules checked at math-work commit `22da630edb0ad5e49fe3517693910bca8e52da91`.

## Exact checked result

The strongest declaration, `A308734Research.restricted_offsets_unbounded`, proves that for every natural B there is a natural n congruent to 7 modulo 8 with the original `OeisA308734.A n`, such that every six-coordinate representation has restricted-square sum greater than B. Its preceding theorem gives n>B and rules out every equality n=s+u²+v² for s≤B.

This is an unconditional auxiliary theorem. It does not establish A n for all n>1, does not refute that statement, and is not an official Left to Solve submission. No root acceptance, merge, or prize is claimed.

## Source review

- The predicate A is imported from the exact registered source. Its definition and the order of the six existential witnesses are preserved.
- FourAdic separates the all-even and all-odd alternatives. It does not assert the false unrestricted equivalence A(4n)↔A n; A1 is false whereas A4 holds. The equivalence for multiples of eight and subsequent powers of four has the required scope.
- WitnessCheck uses ordinary exact natural-number decision procedures. Its soundness and completeness concern precisely the half-open interval from lo through lo+count−1. No empirical search is substituted for these declarations.
- PrimeSquareLift starts from the genuine finite-field two-square congruence. At least one coordinate is a unit. Adding p to that coordinate preserves the residue modulo p and changes it modulo p²; one choice avoids the specified residue modulo p².
- OffsetBarrier maintains both CRT classes, residues x=1 and y=2 modulo8, and every earlier obstruction. For the next excluded offset s it chooses a fresh prime p=3 modulo4 greater than both the current modulus and S. This proves coprimality and ensures 0<S−s<p. The local residual is divisible by p but not p², which contradicts the imported two-square criterion.
- The final represented input uses S=9^B+1=(3^B)²+1 and the actual CRT coordinates. Thus it simultaneously has a valid six-coordinate witness and the claimed gap. Applying the gap to the restricted-square sum proves the last declaration.
- No weakened root statement or added hypothesis is hidden in these auxiliary signatures. The complete root remains separate and unfinished.

## Actual execution evidence

Hosted run: https://github.com/tharunekam/math-work/actions/runs/47286518860  
Job: https://github.com/tharunekam/math-work/actions/runs/47286518860/job/144884383619

Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

All four source compilation commands exited zero. The downloaded artifact contains an exactly empty stdout/stderr log for each of the four modules. All ten actual axiom reports were matched to the receipt and allow only propext, Classical.choice, and Quot.sound; witness_iff uses only propext. A dependency on the upstream unfinished conjecture would introduce sorryAx and fail the audit.

The root independently decoded the unique raw receipt, verified its SHA-256 `faf64d5017ac7b7cf1aaf1c2aba33ae113f72da88c6635e958b3d88e0775c426`, recomputed all source hashes, and matched every actual axiom line. The independently downloaded artifact ZIP has SHA-256 `cff14287fe7a07118965fe3bfb8278b77aa6a32c2377a00ea4ea589a3edd8678`; its receipt is byte-identical to the log-embedded receipt. The source author's separate replay is labeled as such.

The full raw job log, complete artifact text files, exact workflow at the checked commit, extracted checker script, invocation record, raw receipt, and replay verifier preserve the commands and evidence. The upstream registered source itself contains the open conjecture and emits its expected sorry warning when built; none of the ten audited declarations depends on it.

## Decision

Accept the four modules as checked research helpers on w25. Keep the full target IN_PROGRESS with one unresolved root sorry, official_checked=false, and no publisher-ready marker. Continue the global arithmetic argument.
