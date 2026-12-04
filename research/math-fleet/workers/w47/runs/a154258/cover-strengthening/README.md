# Bounds for a periodic obstruction

A relaxed cover using 21 odd primes of arbitrary sizes is impossible for both parities. Every periodic obstruction therefore needs at least 22 distinct odd primes. The independent small-case validator compared 54 decisions, including 25 feasible and 29 infeasible cases.

Compile with `c++ -std=c++20 -O3 wide.cpp -o wide`. Run `./wide 1000000000000 P 21 4` with P=0 and P=1. There are 730 and 720 distinct admissible shifts. A free slot in the relaxed search may cover any four shifts. To enumerate the primes having a residue class of size greater than four, partition the shifts into four buckets. At least two of any five congruent shifts occur in the same bucket. Their nonzero difference is divisible by the prime. Factoring the within-bucket differences suffices. Negative results for the stronger relaxed cover exclude actual covers.

The smaller runs used `c++ -std=c++20 -O3 cover512.cpp -o cover512` and `./cover512 1000000000 P 19 512 3` and store their own receipts. See ../finite-cover/EIGHTEEN.md for the covering interpretation.
