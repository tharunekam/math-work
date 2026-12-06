# MSE3336724. Two unconditional bounds

If a composite integer N=k⁴+1 passes the base-three Fermat test, the multiplicative order of 3 modulo N is greater than 700. For every prime divisor q of N the complementary factor N/q is greater than 701. Both conclusions hold for arbitrary positive k.

Run `node replay.js` from this directory. It verifies the complete elliptic point-order chains by invertible affine arithmetic and trial-divides their leaves. The earlier recursive verifier checks all Pocklington and norm-one certificates. The enumeration then reconstructs each cyclotomic component and each full factorization, compares the results for every order d from 1 through 700 with the recorded divisor tables, and checks the complementary factors 2 through 701. The receipt is the JSON output of the replay. The original existence question is open.

There are 1823 elliptic roots, 8107 checked elliptic steps and 1500 entries in the elementary certificate table. The overlap of tables is harmless. The six replacements in repairs.json supply the roots originally missing from shards.json. Probable-prime tests guided certificate discovery only. Their results play no role in verification.

Across the 700 order enumerations, 927744 product pairs satisfy the order-divisibility congruence and 788 remain after the modular fourth-power sieve. An integer fourth-root check and an exact modular power leave only the prime moduli 2, 17, 257 and 1297. An order row also includes proper-order divisors, so this count concerns product pairs across the whole calculation.
