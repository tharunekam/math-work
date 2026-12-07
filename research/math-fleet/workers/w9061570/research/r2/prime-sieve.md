# Registered R2 prime search

SHIN09-git's canonical R2.H1 asks for a prime

    ((35730 · 10^(12460+83338t))+1)/83339,  t≥2.

The original reduction uses the primality of this quotient to produce a witness for the decimal fixed point. The present search excludes 3151 of the 4094 permitted indices 2≤t≤4095 using proper prime factors at most 120000. At 2≤t≤255 the extended sieve certifies 224 out of 254 with factors up to 60000000. In particular t=2 is excluded by 5843. The records at t=0,1 (17 and 7187) are controls, outside the registered range.

The code enumerates each prime and uses modular exponentiation plus periodic residues in t. For the exceptional prime dividing 83339 it computes the numerator first modulo 83339 times that prime, then performs exact division. Every reported factor is rechecked in that exact-division formulation regardless of the sieve branch. Quotients exceed all reported factors. The two submitted parameter arrays carry the least factor found in the stated range, or zero if none was found there. Run `node r2_prime_sieve.mjs` to reproduce them.

The remaining rows have no primality verdict from this sieve. The search concerns only the existing registered step and grants no claim on its original reduction or its H2 theorem.
