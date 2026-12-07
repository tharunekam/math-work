# A finite lower bound for the actual Erdős 203 multiplier

For every m up to 10,000,000 coprime to 6 there is at least one prime of the form 2^k 3^ℓ m+1. The checker produces 3,333,333 individual Lucas certificates. One generator has full multiplicative order p−1 for each asserted prime. Every distinct prime factor of p−1 is known from the complete factorization of m and the two exponents. The Fermat check only speeds rejection of candidates. The receipt commits to the full ordered witness sequence by SHA-256 and records its exponent histogram.

The largest prime in that run is 97,250,848,014,337 at m=7,728,803, k=22, ℓ=1. The independent C++ implementation verifies the trace by deterministic trial division. Its [independent replay](independent-ten-million.txt) covers every admissible m through 10,000,000. Small-multiplier bounds constrain any actual solution, regardless of how it might be proved.

```sh
python3 witnesses.py 10000000 --rows trace.csv >replayed.json
diff -u receipt-10000000.json replayed.json
c++ -O2 -std=c++17 trial.cpp -o trial
./trial 10000000 trace.csv
```

The optional block_primes.py and compile_blocks.py generate and check actual closed Mathlib primality proofs in blocks of 96 rather than assuming the Python primality conclusion. The computational receipt above is independent of this Lean build.
