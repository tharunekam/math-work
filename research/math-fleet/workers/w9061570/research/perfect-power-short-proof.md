# A shorter perfect-power exclusion

Let D(u) be the smallest power of ten strictly greater than the positive integer u. The code for a prime power p^a is p D(a)+a. Appending this code multiplies the place value by D(p)D(a).

For a≥2, the new kernel-checked `factor_exponent_replacement` lemma proves that replacing a by two cannot decrease the ratio of the entire code plus one to the underlying product. It includes arbitrary prefix and suffix contributions. The separately checked concatenation bound also gives the simpler contribution estimate D(p)D(a)/p^a ≤ 10D(p)/p².

## Square fixed points

The positive repeated-prime contributions multiply to G=10^27/402245102011858274169. A square has even prime exponents. Its code ends in an even digit, so a square fixed point must be even. The first block therefore belongs to prime two, with a leading-place loss at most 3/10.

Let q≥43 be its largest prime, let a be the exponent of q and set E=D(a). Removing the terminal block gives q^a < (3G/10)D(q)E. Since D(q)≤10q, a≥6 would imply q^5 < 100(3G/10). The comparison at q=43 contradicts this inequality. The exact integer form is now kernel-checked as `terminal_exponent_at_most_five`.

Thus a≤5. A square has a positive even exponent, leaving a=2 or a=4. The case a=2 would make the square congruent to 2 modulo 5, excluded by the already checked `square_ne_decimal_two`. The case a=4 makes the final two digits congruent to 2 modulo 4 because q is odd, excluded by the new `square_ne_odd_tens_four`.

A square fixed point would consequently have largest prime at most 41. The previously complete all-multiplicity37- and 41-prime enumerations exclude this range.

## Higher perfect powers

When every exponent is at least three, the corresponding contribution is at most 10D(p)/p³. Only primes two and three have a contribution exceeding one. Their product is 1250/27. If two is present, the first-block loss gives a total budget 125/9. If two is absent, the budget is at most 100/27, which is smaller.

For any largest prime q≥43 this gives 9q³<1250D(q)≤12500q. The new `cube_full_maximum_prime_bound` proves q≤37 from this exact integer premise. The complete small-prime enumeration supplies the remaining exclusion. Every d-th power with d≥3 has all exponents at least three, so this covers all higher perfect powers.

## Formal scope

The four arithmetic declarations in `SquareWidthObstruction.lean` passed the pinned Lean 4.33.1 kernel with clean output. Their axiom closures contain only `propext` and `Quot.sound`. The general concatenation and exponent-replacement lemmas have their own clean receipt. The complete perfect-power statement still uses the ordinary decimal-factorization argument and independently replayed finite enumeration. Its connection to the original registered `a` definition remains unfinished. The registered existence conjecture remains open.
