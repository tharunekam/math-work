# G97: full odd 37-wheel low-survivor basin at lower height

The exact registered statement is unchanged (blob 0272067ceb5dbe22f40398c65439db9d639994f3). The selected interval [1808757749704855, 1999999999999999] lies between the earlier MITM band ending at 1.8 quadrillion and G57 starting at 2 quadrillion. The whole eligible inventory is constant (2116 pairs, 2107 distinct shifts, 792 even shifts); every eligible residual is >4093. The fixed odd parity plus 11 odd CRT prime coordinates through 37 give 3710369067405 odd classes modulo 7420738134810.

Adapted from G95 global.cpp/global-audit.cpp (a3704966ef1ebe79a0259c53fef29911e5ac0238). At a branch with surviving set S and unassigned primes, the number of possible deletions is at most the sum of maximum bucket sizes; replacing two separate maxima by their exact maximum two-bucket union tightens this upper bound. Pruning only when the lower survivor bound exceeds the cutoff retains every low-score class. Pruned mass plus enumerated leaves accounts for every odd class. Primary uses dynamic coordinate order and disjoint pair-union bounds; audit uses fixed order bitsets and independent Catalan binomial inventory/CRT idempotents. Both complete lists coincide. Exact global rough minimum 98 occurs uniquely at residue 7142988166041. There are exactly 3146 classes of score <=112. All 81058 lifts classified: 1731809 indexed representations, 1712117 distinct prime occurrences, min 5 uniquely at 1933534342150975, max 40, no zero. The two census programs are separate translation units with distinct arithmetic, screening and deterministic bounded MR tests. Compact certificate establishes the minimizer exactly, including all 2116 indexed pairs, 750 proper divisors, 37 Fermat witnesses, 1315 even residuals and 5 primes with 49 recursive Lucas nodes.

Reproduce in this directory:
```sh
g++ -O3 -march=native -std=c++17 primary.cpp -o primary
g++ -O3 -march=native -std=c++17 audit.cpp -o audit
./primary 112 > primary112.tsv 2>primary112.log
./audit 112 > audit112.tsv 2>audit112.log
cmp primary112.tsv audit112.tsv
g++ -O3 -march=native -std=c++17 census-primary.cpp -o census-primary
g++ -O3 -march=native -std=c++17 census-audit.cpp -lgmpxx -lgmp -o census-audit
./census-primary primary112.tsv > census-primary112.tsv 2>census-primary112.log
./census-audit audit112.tsv > census-audit112.tsv 2>census-audit112.log
cmp census-primary112.tsv census-audit112.tsv
node verify-compact.mjs compact.json
sha256sum *.tsv *.log
```
The compact verifier reconstructs every registered residual and all index multiplicities; positive codes are divisors, negative codes are Fermat witnesses, and zero codes require exact recursive Lucas primality. No probable-only minimum certificate. The ordinary Lean verification of the earlier 6286-bit target remains complete (run47459347080, all eight middle shards and registered job succeeded); no rerun. Historical best a(n)=3 unchanged. No universal proof or upstream filing. No extension of contiguous coverage.
