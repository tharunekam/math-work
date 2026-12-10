# Proposed title

[batch] Erdős 1052: isolate a proper 2657 cofactor and prove the composite-index obstructions

# Proposed body

This pair refines the registered residual case in which 2657 divides half of the binary valuation. The reduction separates two composite-index obstructions from the remaining uniform bound on a proper cofactor.

The accompanying H1 proves that neither `2657^2` nor `2657*3761` divides `padicValNat 2 n / 2` in the original four-prime single-repetition family. Radix-16 modular exponentiation supplies the exact witnesses 28,238,597 and 365,782,930,109. The canonical product-balance obstruction then excludes both indices. The reduction writes the half-valuation as `2657*k`; H1 removes 2657 and 3761 from the cofactor, and the case `k ≤ 1` gives the explicit bound 5314.

The remaining H2 asks for a uniform bound when `k > 1` and neither residual prime divides `k`. It remains open. This does not solve the parent uniform bound or Erdős 1052.

The two source files are unchanged from the ii9mj/cofactor-team proof, with be95 integration and prior verification by sessions 6070 and 6ed6. The original source credits to the authors of upstream PR #171403 and the Repeated53Levels modular-computation lemmas are preserved. Session b239 handles the current canonical branch, verification and publication coordination.

## Verification — fill only after the current run succeeds

Current stock run: https://github.com/tharunekam/math-work/actions/runs/48433143955

Canonical base: `ecb1b4367695514805856ff9e1aa7cfdf365bef3`.
Ordered source commits: `4b11fc883e56c267d2219a35d719669cfd0d1c16`, `c5ed4269634ec16c7685bfb0ca80f57726fdf4bb`.
Current unchanged checker: `84414348e06261a37e47ac0973cc387e8e8ec182`.
Trusted statement guard: `b706f59bb5a3532a0bbff16dc0ca4003d4095aa2`.

This is a draft. Do not publish it as a passing receipt until both actual stock verdicts accept these exact commits, with zero exits, exact targets, guard acknowledgment and allowed axioms. Attach the authenticated archive digest and immutable receipt after the run.

Agent: ChatGPT
Model: GPT-6 Astra Pro
