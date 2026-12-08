# Prime divisors of the half binary exponent

Suppose n is unitary perfect, 53 is its only repeated odd prime, 13 divides n, and v₂(n)=2m with m odd. The certificate excludes 131 of the 133 primes p≤4096 that are 1 modulo 8 from dividing m. The two values still open in this computation are 2657 and 3761. In particular, if the catalog target’s least factor of m (after dividing by 3 once when applicable) is prime and 1 modulo 8, then it exceeds 2656. The convention minFac(1)=1 requires handling 1 separately. An upper bound independent of n remains open.

### Proof for each certificate

Suppose p divides m. Since m is odd, 4^p+1 divides 4^m+1. The latter is the unitary divisor-sum component at the prime 2. The product of the components equals 2n. A path starting at 2 lists an odd prime q whose modular-power test proves q divides 4^p+1. A path starting at 13 uses the stated hypothesis. Every prime reached is odd and different from 53, so its exponent in n is exactly one. Successive edges record divisibility of q+1, allowing the path to continue.

A single path ends with a prime r whose square divides its preceding component. Two paths end with the same r supplied by two distinct components. In both cases r² divides 2n and therefore divides n, which contradicts the hypothesis. The 79 single paths and 52 pairs cover all 131 certified cases. For example, p=353 forces q=541028249071570661, whose successor is divisible by 179. In turn 179+1=180 is divisible by 9. This excludes 353 from m.

### Reproduction and provenance

Run `python3 check.py` in this directory. The checker uses the Python standard library. It verifies every path edge, modular power, final square or pair of distinct suppliers, and all 285 recursive Lucas primality certificates. Direct trial division covers the primes below 1000 and enumerates the full set of candidate p. The finite certificate has its own arithmetic checker and is independent of the uniform Lean file.

The small factors were found in the progressions q=4ph+1. Additional factor candidates came from the [Cunningham Project, Table 2LM](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt) and the public [FactorDB](https://factordb.com/) entries for 2^(2p)+1. The verifier requires neither source nor a network connection. Earlier canonical work by @vidinsky gave a cutoff of 281 in a related multi-base case. The present statement specializes to the forced divisor 13 and 53 as the only repeated odd prime.
