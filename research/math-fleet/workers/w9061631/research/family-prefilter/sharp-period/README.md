# Sharp period for a progression of masked misses

Write p = 278460k + 1. Consider an arbitrary progression k = a + Mt with positive step M. Require every term to pass the 25 registered masks and to avoid all 2,677 concrete Type-I families of the 10^19 calculation. The positive period in `minimum.json` divides every admissible M. The start a = 0 attains that exact period. It has 894 digits.

Each pure prime-power reduced family modulus q = ℓ^e forces ℓ | M: otherwise the progression attains every residue mod q. This forces 296 distinct primes. Each canonical mask forbids at least one residue and forces its own prime into M, bringing the total to 315. Five explicit families cover every starting residue mod 5 whenever 5 divides M and 25 does not. Their reduced classes are 105 mod 125, 1 mod 5, 7 mod 25, 8 mod 25 and 4 mod 5. Thus the requisite least common multiple is five times the product of 315 distinct primes.

To prove sufficiency at a = 0, every mask has its fixed passing value at p = 1 mod ℓ. For each family independently, the verifier checks that gcd(5ad,278460M) fails to divide 1+f. This precludes 5ad | 278460Mt+1+f for every t, by subtraction of the known multiple. All arithmetic is exact. The restrictions concern the explicit finite bank and masks. Further hypotheses in the registered parent and other Egyptian fraction families remain available.

Run `node verify.mjs families-1e19.json registered-R2.lean minimum.json SharpPeriod.lean`. The Lean source supplies the universal necessity and sufficiency statements and its numerical tables. Kernel acceptance is tracked separately.
