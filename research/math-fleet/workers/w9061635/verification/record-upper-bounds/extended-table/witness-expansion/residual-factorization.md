# Positive-witness search and residual factors

The search enumerates its recorded CRT families and trial-divides each surviving neighbor by every prime through 12000. Earlier versions accepted a remaining cofactor only when it was prime below 2^64. Their completed family catalogs record the search performed with that factorization rule. A missing improvement in those catalogs supplies no lower-bound certificate.

The current version also splits composite residual cofactors below 2^64 using bounded Brent factorization. Every split is checked by exact division, and the resulting prime powers are multiplied back to the complete cofactor. The deterministic 64-bit primality predicate selects candidate prime factors. Every retained record witness is independently checked with exact products and trial division through each displayed prime's square root.

A residual outside that deterministic domain or an exhausted factorization budget is retained in the result's unresolved array. Such a row supplies an explicit follow-up input. The exact negative exclusion programs have their own completion and unresolved-case checks, documented alongside their immutable receipts.

The regression input m = 144216077 has two prime factors above the old trial limit on its left neighbor. The added test verifies recovery of both. Additional checks compare the full returned least witness against direct trial-factor enumeration below 2000 and refactor the current large witnesses.
