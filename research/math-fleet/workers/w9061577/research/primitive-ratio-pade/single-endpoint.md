# Single-endpoint continued-fraction certificate

This variant has the same CLI and proof scope as `ratio-cf-fast.cpp`. It computes the quotient sequence of the lower dyadic endpoint and validates the entire prefix against the upper endpoint in one comparison, once its last denominator exceeds the requested bound.

Let the lower endpoint be (L/D) with (D) a power of two and the upper endpoint ((L+1)/D). At zero-based Euclidean step (n), let (x,y) be the current state, (q=lfloor x/yfloor), (r=x-qy), and (A/B) the corresponding convergent. Induction on the remainder recurrence gives

$$D A-L B=(-1)^{n+1}r.$$

At odd index the right boundary of the coefficient cylinder is (A/B); the upper endpoint lies strictly to its left precisely when (r>B). At even index the right boundary is ((A+A_{n-1})/(B+B_{n-1})); its signed separation from the upper endpoint is (y-r-B-B_{n-1}) before division by positive denominators. Since the lower endpoint is already in the closed cylinder, its strict upper-endpoint test ensures every intervening irrational has the entire prefix. On a failed certification the precision doubles and provisional counts are discarded. This also proves the validity of prefixes when a dyadic endpoint has dual finite expansions.

Only the denominator needs to grow as a full integer. The numerator recurrence is carried modulo (2^{64}) using unsigned arithmetic. If a reconstructed cubic residual passes the modular filter, the exact numerator is (A=(LB+(-1)^{n+1}r)/D); the code checks the exact divisibility and the saved residue before testing the original signed equation and coordinates. Positive controls in both signs are important because one of them is an upper convergent.

Run `node cylinder-audit.mjs` for an independent finite check of the cylinder and numerator identities. It tests 30,640 rational brackets, 114,439 reconstructed numerators and 11,268 certified prefixes. Every certified prefix agreed with the direct upper-endpoint Euclidean expansion and two independent strict interior test points. The exact identities above justify the unbounded use of the program. Compile with `g++ -O3 -std=c++17 ratio-cf-single.cpp -lgmpxx -lgmp -o ratio-cf-single`.
