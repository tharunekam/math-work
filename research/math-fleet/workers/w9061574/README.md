# Erdős 203 — full multiplier problem

The exact target is `proofs/Erdos203.erdos_203.lean` with formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Both exponents range over all natural numbers. The desk assigned the exact root, lead role, zero other workers. Only the prerequisites R1.H2 and R2.H2 have landed.

## First constructive calculation

A pure odd-power factor of a perfect-power multiplier can only handle an adjacent pair of exponents when the same odd divisor divides consecutive integers, which is impossible. The Sophie Germain branch from R2 also misses both adjacent diagonals. We therefore protect both complete diagonals simultaneously using ordinary divisors.

Take m = 165952680463, congruent to 1 modulo 6. On (t,t+1) the term is 3m·6^t+1 and 5 always divides it. On (t+1,t) the term is 2m·6^t+1. Use the rows below.

| t | factor |
|---|---|
| 0 mod 2 | 7 |
| 1 mod 4 | 37 |
| 3 mod 8 | 1297 |
| 7 mod 16 | 17 |
| 15 mod 16 | 98801 |

The last two divide 6^8+1 = 1679617. The CRT solution above is in a class modulo 16926659444730; either inequality d≤m<2m·6^t+1 or d≤m<3m·6^t+1 ensures properness. The candidate is a research certificate for two infinite families, not a claimed root witness. `research/DiagonalCover.lean` is the first source; pinned Lean execution follows.

## Remaining mathematical obligations

1. Determine precisely which further exponent pairs this same congruence class covers, using the full residue of 2^k 3^l and allowing correlated exponents.
2. Test whether those simultaneous modular constraints are compatible with additional perfect-power constraints, while retaining proper divisors and coprimality to 6.
3. Quantify the limits of the upstream one-rectangle-per-prime hypotheses separately from a cover by the full modular fibers.
4. Produce one certificate covering every remaining pair and use the canonical exact root checker only after such a proof exists.

The unconditional verified-root count for this worker is zero at this checkpoint.
