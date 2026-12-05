# At least 39 mixed moduli are necessary

Let a finite family of residue classes have distinct odd moduli greater than one. Call a modulus mixed when it has at least two distinct prime factors. If the family covers the integers, it contains at least 39 mixed moduli.

## Digit box

Write the common period as D = ∏ p^h(p), with h(p) the largest exponent of p in a modulus. Every residue modulo D corresponds by CRT to a tuple of h(p) base-p digits for each p. For every digit position j from 1 to h(p), remove one of the p possible digit values. If modulus p^j occurs, erase the j-th digit of the representative of its class modulo p^j, counting from the least significant digit. Distinctness of moduli ensures there is at most one such value to erase. At positions with no corresponding modulus, erase an arbitrary value.

The surviving product box is nonempty. Its elements avoid every pure prime-power class, since matching that class would match its erased digit. Choose each surviving digit independently and uniformly from its p−1 possibilities. For any modulus m dividing D, its residue class fixes v_p(m) digits for each p dividing m. If one of those digits was erased, its probability is zero. Otherwise its probability is exactly 1/B(m), where B(m) = ∏ (p−1)^v_p(m). Consequently the sum of 1/B(m) over the mixed moduli of a cover must be at least one.

## Finite order statistic

For odd primes p, p ≤ (p−1)^2, hence m ≤ B(m)^2. To enumerate all mixed moduli of weight at least 1/96, it suffices to factor odd integers from 3 to 9216 and retain those with at least two distinct prime factors and B(m) ≤ 96. There are 37 with B(m) < 96 and six with B(m) = 96. The 38 smallest denominators are

    8 12 16 20 24 24 24 32 32 32 36 40 40 44 48 48 48 48 56
    60 60 64 64 64 64 72 72 72 72 72 80 80 80 84 88 88 92 96.

The sum of their reciprocals is 79693/79695. An arbitrary family of at most 38 distinct mixed moduli has total weight at most this value. Since it falls short of one by 2/79695, that family leaves a point of the digit box uncovered. The arithmetic can be reproduced with the Python standard library by running `python3 check_mixed_weights.py`.

The proof allows any finite number of pure prime-power moduli. It leaves the original Erdős question open for systems with 39 or more mixed moduli. The earlier R1 and R2 reductions construct a cover from a set of repairable holes, and R3 constructs one from a repeated-prime cover. This necessary condition takes a different direction and supplies no witness for those reductions.

[Canonical reduction statements](https://lefttosolve.com/p/Erdos7.erdos_7)
