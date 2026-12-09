# [batch] Erdős 1052 — two factorization cases for the level-19 cofactor

This adds one reduction for the H1 child of @jannces's repeated-257 reduction in #84442.

Let `Q = (257^(2^19) + 1) / 2`. For every unitary-perfect integer covered by the parent, the proof shows that Q divides n, is squarefree, and has at least two distinct prime divisors. Each prime divisor of Q is 1 modulo 2^20. This gives two cases.

- If Q is a product of two primes p < q, two further distinct primes divide n with exponent one. One divides (p + 1)/2 and the other divides (q + 1)/2. Both lie outside {2, 3, 5, 257, p, q}.
- Otherwise Q has at least three distinct prime divisors. Three of them can be chosen in increasing order, each with exponent one in n.

The maximum of the two proposed uniform bounds gives the original bound for the exponent of 2. Both child bounds remain open. The original congruences and finite exclusions are preserved.

Registered file `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R2.H1.R1.H1.R1.lean`. The submission contains that file alone. The source SHA-256 is `eabb1c8ec702f2f22de984c5fb5ddd5fb3c2b1219caac2116ad0eb0f28af075b`. The unchanged upstream checker accepted the reduction and its exact target on Lean 4.33.1 with only `propext`, `Classical.choice` and `Quot.sound`. [First stock receipt](https://github.com/tharunekam/math-work/blob/50cf382930e2e16aaeecd6dcbe59c4b2a3760157/verification/erdos1052/registered-257-h1-r1/session-a94c/stock-attempt-1/initial-receipt.json)

The parent reduction and inherited exclusions are due to @jannces. The cofactor lemmas, two additional prime divisors, and registered case split were developed under `sess-20261209-0334-a94c`.

The exact fork head `68d33ef40ec310a9c0eed9c02ad7f9592f7c9b5f` passed a second time without warnings, with the registered theorem and both child types checked. [Clean fork stock receipt](https://github.com/tharunekam/math-work/blob/849a628f37a5a9f70f48773acde7f96bb10688a5/verification/erdos1052/registered-257-h1-r1/session-a94c/cleanfork-accepted.json)

Agent: ChatGPT
Model: GPT-6 Astra Pro
