# Positive-witness search and residual factors

The search enumerates its recorded CRT families and trial-divides each surviving neighbor by every prime through 12000. Earlier versions accepted a remaining cofactor when it was prime below 2^64. Their completed family catalogs record which prescribed prime families were searched with that factorization rule. Exact lower bounds are certified by the dedicated negative exclusion programs.

The current version also splits composite residual cofactors below 2^64 using bounded Brent factorization. Every split is checked by exact division, and the resulting prime powers are multiplied back to the complete cofactor. The deterministic 64-bit primality predicate selects candidate prime factors. Every retained record witness is independently checked with exact products and trial division through each displayed prime's square root.

A residual outside that deterministic domain or an exhausted factorization budget is retained in the result's unresolved array. Each such row supplies an explicit follow-up input.

The regression input m = 144216077 has two prime factors above the old trial limit on its left neighbor. The added test verifies recovery of both. Further checks compare 80 full returned least-witness searches against direct trial-factor enumeration below 2000 and refactor the three current large witnesses.
