# Canonical Rule 30 left diagonals and western Hamming changes

This request checks seven standalone research modules and 18 independently specified public theorem types in the canonical Lean 4.33.1 environment. It combines the canonical single-seed finite-support lemma, the conditional western Hamming argument, a finite-alphabet obstruction, diagonal phase words and reset clocks to derive arbitrarily far eventually-black moving diagonals and an unconditional lag-two lower bound on western state changes. The final assertion has arbitrarily many negative sites per sufficiently late row; the sites can vary with time. It is not an assertion about a fixed site or the center.

The unbounded black-diagonal result is prior mathematics: the sponsor materials credit Tigran Nersissian for unbounded diagonal periods. This packet ports and assembles the needed reasoning into actual FormalConjectures types; compare Rule30LeftUnbounded.D_infinitely_many_black, Rule30LeftReset and Rule30ClockNearSquares in WolframInstitute/Rule30PrizeKit at 9cf48d591785a51168f591c763de379ae7bb22b6. No sponsor-library module is imported. Candidate sources import the actual canonical module, Mathlib, or prior modules in this packet.

The runner requires formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, the exact compiler binary, and all manifest dependencies. The driver checks sources and runtime before and after compilation, compiles explicit type guards with unique nonce-bound axiom reports, and records complete command stdout, stderr, exit status and resource bounds. Only propext, Classical.choice and Quot.sound are allowed. Merely staging this packet is not verification. Even a passing run records full_target_proved:false, official_oma_verdict:null, and upstream_merged:false.

## Compiler-diagnostic repair

Run 47306156781 reported: CanonicalPhaseWords.lean:34:67 required a proof of N j ≤ N j + n for the induction hypothesis. The transitivity step now applies ih (by omega). The exact public theorem types, all other sources, and runtime bounds remain unchanged. No acceptance is implied by staging this request.
