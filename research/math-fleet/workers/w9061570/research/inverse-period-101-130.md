# Terminal singleton prefixes of multiplicative order 101 through 130

For any fixed point ending in a prime of exponent one, the multiplicative order of ten modulo the preceding cofactor minus ten now exceeds 130. The complete 30-order range from 101 through 130 covers 197,871,893 exact denominators and 1,103,524,768 eligible widths, with zero compatible prefix encodings. [Full accounting and earlier bounds](inverse-period-120-complete.md)

The factorizations of 10^k − 1 at all 30 orders were reconstructed from the public repunit table and checked by multiplying their prime powers. Its raw SHA-256 was 7c8e84ccb44fdcdf465e4e550910edff1bb833a8b8305822a79100620bdd0664. [Repunit table, second page](https://stdkmd.net/nrr/repunit/tm.cgi?p=2)

The 347 listed prime occurrences were certified by full factorizations of p−1 with Lucas witnesses, or by nine elliptic chains totaling 70 steps. PARI/GP generated and validated the nine chains. The replay below independently checks them by affine and Jacobian arithmetic, including discriminants, unit denominators, the order equation and the exact Hasse inequality. The terminal primes have recursive Lucas certificates. [PARI/GP primecert](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#primecert)

Run `node inverse_period_new_runner.mjs` in this directory. The optional `--independent` flag uses recursively visited divisors, actual modular powers of the inverse of 10, and an independent decimal parser. A list of order numbers after the script limits the replay. The JSON file binds both positive input evidence and the expected search counts. These are finite arithmetic certificates.

