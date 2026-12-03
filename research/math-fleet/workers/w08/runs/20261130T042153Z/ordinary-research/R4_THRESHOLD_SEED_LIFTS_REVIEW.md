# Independent review: aligned seed lifts

**Result: PASS as an ordinary mathematical proof. No Lean compiler was invoked.**

The reviewed note is `R4_THRESHOLD_SEED_LIFTS.md`, SHA256 `ad1ad9401697cbdd9131da675c035b739500d898b2cb4bf6c647bd9a9f5a4a6c`.

The displayed modulus factors correctly, its totient is exactly 469202530148352000, and modular exponentiation independently confirms the proposed period. Euler's theorem supplies the symbolic proof for every multiple. The lifting formula preserves the exact deep-R4 alignment and all fixed admissibility parameters.

The carry argument includes the initial member: the seed has eighteen high digits, while each positive lift appends only digits 22. This gives exactly e−1 quotient carries. The separated low digit 12 contributes precisely one more, and only offset 12 contributes to the window valuation. Both valuations are e. The upper bound on the quotient proves the strict squared-size failure; positivity and the growing exponent prove arbitrarily high endpoints.

Independent arithmetic checked nine appended-block lengths, including zero and 1,000, and six actual-family modular lifts, including multiplier 1,000,000. The latter use modular exponentiation and do not pretend to materialize astronomical endpoints. See `SEED_AND_SEMIPRIME_INDEPENDENT_AUDIT.json` for exact evidence.

This family pays prime 23 and, by the existing full R4 admissibility theorem, all primes at most 19. Payment at every other large prime and full-window divisibility remain unproved. The reviewed construction is a local threshold obstruction, not a counterexample to the existential Erdős problem.
