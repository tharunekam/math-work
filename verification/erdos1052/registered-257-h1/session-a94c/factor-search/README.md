# Small prime divisors of 257^(2^19) + 1

Every odd prime divisor q has ord_q(257) = 2^20, so q = 1 + k·2^20. The program scans a closed interval of k. It tries both possible nonzero residues of q modulo 3.

For any prime q = 1 + k·2^level, let x = 257^(2^(level-1)). When x ≡ −1 (mod q), Euler's criterion gives (257/q) = (−1)^k. Quadratic reciprocity gives (257/q) = (q/257). The search uses this necessary condition, then sieves by primes through 65,535 and tests survivors with exact unsigned 128-bit modular squaring. The sieve preserves q when it equals a sieve prime. A modular hit also needs an independent primality decision for an argument that requires q prime.

For level 4 the search recovers all five odd prime factors of 257^8+1. The summary script verifies their product, verifies any level 20 modular hits with Python's modular exponentiation and checks that the ranges are contiguous. An empty interval produces a lower bound on odd prime divisors. A bound on the exponent of a unitary-perfect number requires a further argument.

Run the following from this directory. A single C++ process uses one CPU and about one megabyte of sieve memory.
 
```sh
g++ -std=c++17 -O3 -Wall -Wextra -Wconversion -Werror sieve.cpp -o sieve
nice -n 15 ./sieve 4 1 15000 > control.log
nice -n 15 ./sieve 20 1 2147483648 > sweep.log
nice -n 15 ./sieve 20 2147483649 17179869184 > extension.log
python3 summarize.py sweep.log extension.log > summary.json
```
