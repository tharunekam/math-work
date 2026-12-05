# Seven exact Fibonacci-period prime sets

For each D in {1200,1320,1440,1512,1680,1920,2160}, consider every odd prime p whose Fibonacci state returns to (0,1) modulo p after D steps. For each input parity, no choice of one residue per such prime covers all admissible shifts F_s + F_t². The seven sets contain 28, 28, 30, 29, 33, 29 and 38 primes, respectively. These are seven separate assertions.

For a fixed D the primes are exactly the odd divisors of gcd(F_D,F_{D+1}−1). The replay computes this gcd exactly, divides out every prime and checks that the remaining cofactor is one. It proves primality by trial division for small numbers and by recursive Lucas certificates for larger numbers. The dictionary in factorizations.json is keyed by D/2.

The first search takes 8,192 distinct admissible index pairs per parity in a full period. For each prime it partitions these pairs by the shift modulo p. At a search node a necessary condition for covering the remaining points is that the sum of the largest available residue-class weights reaches the total weight. Branches enumerate all residue classes that could satisfy this condition. An unoccupied class can be replaced by any occupied one. The random seed only determines which genuine pairs constitute the test set. Failure to cover a subset implies failure to cover the whole set. All fourteen searches returned false.

An independent Python replay tests all shifts from indices 2 through 70. It builds integer bitsets for each residue class, uses unweighted pruning and exhaustively tests the surviving classes. Each parity has 2,093 distinct shifts. The replay excludes all fourteen covers using 3 to 123 nodes per case. For each period set and any integer n, some shift of parity opposite to n therefore has n−F_s−F_t² coprime to every prime in that set. For n at least three above the largest relevant shift that residual is positive, odd and at least three. The conclusion permits composite residuals.

Run from this directory with Python 3 and a C++17 compiler.

```sh
python3 replay.py > replay-local.json
cmp replay-local.json replay.json
python3 period_cover.py reservoir-core.cpp factorizations.json /tmp/w47-period-replay 600 660 720 756 840 960 1080
```

search.json contains the fourteen resulting objects. Each records the SHA-256 of the exact text matrix supplied to the C++ search. replay.json contains all fourteen independent results.
