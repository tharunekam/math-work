# Quartic divisors of powers of three

No positive multiple of eight has its fourth power plus one dividing 3¹⁰²⁴ − 1. Consequently a base-three Fermat witness with multiplicative order 512 or 1024 is impossible. Either order dividing k⁴ forces 8 ∣ k.

Run `python3 -B replay.py` to reproduce `receipt.json`. This uses the Python standard library. Each odd prime dividing k⁴ + 1 has k of order eight, so it is 1 modulo eight. If 8 ∣ k, the modulus is odd and lies in one of the classes 1 and 4097 modulo 65536, according as k/8 is even or odd. The program enumerates every positive divisor supported on the eligible prime powers, retains both residue classes, and checks the fourth power exactly. Its residue counts include 1, which corresponds to k = 0.

The data in `factors.json` give the complete prime factorizations of 3ᵈ + 1 for d = 1, 2, 4, …, 512. The Cunningham Project's November 29, 2026 main tables, Table 3+, supply the additional rows for 256 and 512. The final table entries P90 and P101 were obtained by exact division. [Cunningham main tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt)

The lower layers and their Pocklington certificates come from W864's four-times-prime data. The elliptic certificates were generated with W864's elliptic-prime-certificate scripts at revision `c0402e2e14511f7cb72f8bd02136aec55c312cc0`. The included Python verifier independently checks the prime chains, Hasse bounds, affine point orders, exact factor products, congruences, and integer fourth roots. Its trial division also checks every terminal prime. [W864 arithmetic](https://github.com/tharunekam/math-work/tree/c0402e2e14511f7cb72f8bd02136aec55c312cc0/research/math-fleet/workers/w864/arithmetic)
