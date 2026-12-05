# Optimality with arbitrary continuation after fixing 3 and 5

The two initial primes 3 and 5 are fixed, with all 15 residue pairs represented. Suppose that after those choices a verifier may adaptively choose any remaining prime and branch on all of its residues. A leaf uses the strict nonnegative weighted-capacity test from the parent directory. The least number of leaves in this model for the 95-point odd-prime problem is 125.

Every one of the 15 pairs admits a fractional cover, so every pair must branch. Each remaining prime is at least 7. At 13 of the pairs the 7 possible continuations modulo 7 close by the strict certificates, attaining this minimum.

Consider the pair (1,2) modulo (3,5). Choosing 7 has a fractional child at residue 2, whose next assigned prime must be at least 11. This gives at least 7−1+11=17 leaves. Choosing 11 has fractional children at residues 1 and 4. Each needs at least 7 children, giving at least 11+2(7−1)=23 leaves. Choosing 13 has a fractional child at residue 11, giving at least 13+7−1=19 leaves. Every prime of at least 17 gives at least 17 immediate children. The recorded tree using 7 and then 11 attains exactly 17. Reflection i↦96−i identifies the other exceptional pair (2,4) with the same argument.

The remaining total is 13·7+2·17=125 leaves. The pairs can be reached by querying 3 then 5 or 5 then 3. A different first pair, a different leaf criterion, and proof sharing are outside this statement.

Run `python3 verify_fractional.py` and `python3 verify_adaptive_fractional.py` in this directory, then `python3 ../verify_weighted.py`. The first two scripts check the fractional obstructions and the last checks an integral weighted certificate for each terminal case. Each replay uses exact integer arithmetic.
