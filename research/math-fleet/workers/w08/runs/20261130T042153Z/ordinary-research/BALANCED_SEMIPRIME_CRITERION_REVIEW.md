# Independent review: balanced semiprime criterion

**Result: PASS as an ordinary conditional divisibility theorem. No Lean compiler was invoked.**

The reviewed canonical note is `BALANCED_SEMIPRIME_CRITERION.md`, SHA256 `abe3d261bbead970d3081008db30961c1e158d4e28ed192cff1a53c0e52c0373`.

For each coefficient c, the strict ratio corridor puts the units digits of cq in base p and cp in base q above half their respective bases. Both therefore create a carry. The checked boundary identity transfers these carries to the same endpoint without needing a stronger prime-size threshold. Every prime in all L pairs is distinct: a prime larger than L cannot divide two different terms in the consecutive window. Each costs exactly one, so the local carries pay every large prime; the expressly assumed small-prime payment completes the proof.

The exact R4 specialization retains all small-prime admissibility hypotheses. The remaining requirement is one common integer u for which every linear value (M/c)u−1 has the required two-prime factorization and coefficient-dependent ratio. Neither local computations nor separate density results provide that joint input.

The quadratic shortcut is correctly excluded. Four rational affine factorizations force four rational-square discriminants in nonconstant arithmetic progression. Clearing denominators contradicts the classical four-squares theorem. This applies only to fixed common quadratic polynomial identities, not to arbitrary semiprime values or more general parametrizations.

Independent exact arithmetic checked 25,072 eligible local prime pairs, including c=1 and c=19. These checks confirm the carry and valuation identities but make no claim of a shared width-19 endpoint.

Primary sources were opened directly. Pomerance's printed page 642 supports the c=1 attribution; Granville states the classical four-squares theorem. Conrad's numerical L-value caveat is now described accurately. The only change from the preserved prior note is that bibliography paragraph; all mathematics is unchanged.
