# All products of two distinct primes with smaller prime at most 97

Let n=pq for odd primes p<q. If the registered base-10 period divides n−1, both local orders divide that period and their least common multiple divides gcd(n−1,lcm(p−1,q−1))=gcd(p−1,q−1). In particular q divides 10^(p−1)−1. If p=5, n cannot pass the registered base-10 test. This leaves a finite, explicit list of q for each p without any bound on q and without assuming a balanced binary orbit.

The JSON certificate gives complete factorizations of 10^(p−1)−1 for the 23 odd primes p≤97 other than 5. The verifier multiplies all factors back and checks every listed prime. Below 10000 it uses deterministic trial division, and above that it recursively verifies a primitive-root certificate. For a claimed prime r, the certificate gives the fully verified factorization of r−1 and a unit b with b^(r−1)=1 mod r while b^((r−1)/s) differs from 1 for every prime s dividing r−1. Its order is therefore r−1, which forces r to be prime. SymPy supplied candidate factorizations when constructing the JSON; only the Python standard library is required to verify them.

The 149 pairs with q>p include 106 that pass the exact base-10 modular power. The verifier computes d=ord_n(2) by stripping prime factors from p−1 and q−1 and taking a least common multiple. The odd cycle count lies strictly below d. Its possible values from the ratio hypothesis are oddpart(n−1) times powers of 2 up to (n−1)/2. The range alone rules out 97 pairs. For eight others −1 lies in the binary orbit; the exact cycle count d/2 rules them out.

The one remaining pair is p=89, q=1052788969, n=93698218241, with d=526394484. The only possible count from the ratio is 366008665. Binary long division in 2048-bit chunks gives the exact count 263168623. An independent pass through all 526394484 doubling residues also returned to 1 and counted 263168623 odd values. These exhaust the possibilities. Consequently no product of two distinct primes with smaller prime at most 97 is a counterexample to the cycle branch.

Run `python3 small_semiprimes.py` with `small_semiprime_factors.json` in the same directory.
