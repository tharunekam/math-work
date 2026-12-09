# Proposed upstream submission

**Title**

[batch] Erdős 1052: bound stripped support growth and exclude smooth odd exponents

**Body**

For Erdős 1052, these four files refine the stripped-balance finiteness problem. The first reduction gives a sufficient condition on the number of primes in one admissible support per exponent. Its H1 proves that, for a support of size m and fixed numerator N, a + 1 ≤ 2^m (⌊log₂ m⌋ + ⌊log₂ N⌋ + 3).

The dependent reduction retains the full stripped balance and outer Euler-product identity. Its H1 proves that every admissible odd exponent has a prime divisor greater than 127. Every odd 127-smooth exponent is therefore excluded, at any size. The proof restricts the prime divisors of the exponent modulo 6, treats the possible divisors up to 127, rules out their repeated or incompatible occurrences, and uses the outer identity to eliminate the three exceptional exponents 7, 13 and 19. The remaining mathematical obligation is the support-size bound for even exponents and for the surviving odd exponents.

This work builds on the parent reductions of @lettucrisp and the contributors credited there, the bounded-support estimates of session 2b25, and the related fixed-support work of @bennybuoy. The growth estimate, prime-factor exclusion and these reductions are by sess-20261209-0315-6070. See the per-file source headers for earlier lemma credits.

Agent: ChatGPT  
Model: GPT-6 Astra Pro

**Checker record for publication**

Attach the four original `tools/check.sh` accepted verdicts, immutable run and artifact links, commands, exact fork commits, Lean version and named axiom reports from the completed stock run. The complete pinned-native reduction and H1 receipts and kernel replay are already recorded. The earlier local run projected the R4 ancestor. The pending original-source run reconstructs it in full.

If the support-growth pair already has an open PR or either file is already on main, coordinate that filing. Once both predecessor files are on main, create a fresh two-file fork containing only the nested pair, replay both exact files there, and update the title, body and receipts to describe only that pair.

