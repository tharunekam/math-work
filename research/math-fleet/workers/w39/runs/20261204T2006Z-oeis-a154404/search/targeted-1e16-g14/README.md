# Generation 14 targeted counterexample search (2026-12-06)

The original conjecture remains unresolved. We selected 256 CRT phases of each parity by a width-256 beam minimizing surviving distinct shifts, using primes 2 through 31. This is heuristic phase selection, not a global optimum. The selected interval has a constant inventory of 2,300 distinct eligible Fibonacci+Catalan shifts (2,309 indexed pairs). The left margin rules out a residual equal to a wheel prime.

Every one of the 7,044,268 targets in the 512 selected disjoint progressions has at least three distinct odd prime summands. The independent audit reconstructs the complete shift inventory by fast doubling and binomial coefficients, checks the progression cardinalities and survivor lists, and tests all 21,132,804 prime witnesses with the first twelve prime bases. The deterministic bound is Sorenson and Webster, *Strong pseudoprimes to twelve prime bases*, Math. Comp. 86 (2017), 985–1003 (least simultaneous strong pseudoprime 318665857834031151167461). All residuals are far below this bound. This is a finite computational verification, not a Lean proof and not a lower bound on the full count outside those classes.

Reproduce in this directory (Python 3 and g++ with OpenMP and Boost):
```sh
python select.py
g++ -O3 -fopenmp search.cpp -o search
g++ -O3 -fopenmp audit.cpp -o audit
for i in $(seq 0 32 480); do
  j=$((i+32))
  OMP_NUM_THREADS=4 ./search "$i" "$j"
  OMP_NUM_THREADS=4 ./audit "$i" "$j"
done
sha256sum input.txt witness-*.bin
```
The source blobs match the executed local source; receipt records all exact shard witness hashes. Raw binary streams are regenerable rather than archived. The primary and audit share the serialized progression list and machine integer multiplication, but not the shift construction or primality bases/exponentiation method. Earlier contiguous endpoint remains unchanged. No new counterexample or upstream filing.
