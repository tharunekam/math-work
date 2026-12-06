# Fourth-power constraints for the last two admissible orders

Suppose k>1 is odd and 3^(k^4) is 1 modulo N=k^4+1. Write d for the multiplicative order of 3 modulo N. The parent sieve proves that if d has largest proper divisor at most 700, then d is 1519 or 94021 and the corresponding A in proper-parts.json divides N/2. Every prime factor of the listed A is certified in the parent factor ledgers. Each A is a product of four distinct primes congruent to 1 modulo 24. The odd-parameter reduction also proves that 3 does not divide k.

Write D as the product over prime powers p^e exactly dividing d of p raised to ceil(e/4). Since d divides k^4, D divides k. For each of the four odd primes q dividing A there are exactly four values modulo q satisfying k^4=-1. The generator obtains all four from an element of order eight. Independently, the verifier checks 512 distinct valid classes modulo 6AD. This is complete because the four quartic polynomials over prime fields have at most four roots apiece, k=0 modulo D, and k has two possible residues modulo 6. All these moduli are pairwise coprime.

For d=1519 the computation covers 1024 complete periods, or 524288 candidates. For d=94021 it covers 32, or 16384 candidates. Each fails 3^d=1 modulo k^4+1. In particular any odd parameter with the stated order constraint is at least 3049836764501783452840287127325126977408608647. The separate next attainable class for each order appears in the receipt. This restriction does not cover orders whose largest proper divisor exceeds 700, and it is not a witness for the original existence problem.

Run `node generate.js` and `python verify.py` in this directory. The source factorization and proper-order prerequisite are in the parent odd-order-sieve and inverse-700 directories.
