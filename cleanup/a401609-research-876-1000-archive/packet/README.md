# A401609 denominator search, indices 876 through 1000

For each index, the program builds the primorial from the first `n` primes. It visits the positive squarefree integers `d<p_n` in increasing order and records the first one for which GMP returns a positive probable-prime result for `P_n/d-d`. These are precisely the positive divisors of the primorial below `p_n`. The search arguments enforce the bounds 876 and 1000. [OEIS A401609](https://oeis.org/A401609) · [Registered statement](https://lefttosolve.com/p/oeis-a401609)

The file `witnesses.csv` contains the ordered result. Each data row gives the index, its prime, the candidate denominator, the number of eligible denominators tested through that denominator, the bit length of the candidate, the GMP return value, and elapsed wall time for that index. A GMP return value of 1 records a probable prime. Each row supplies numerical evidence only. The exact values of the sequence, certified primality, and the conjecture for all indices remain unresolved by this search.

The test uses GMP 6.3.0's `mpz_probab_prime_p(candidate, 24)`. GMP's test at this setting includes Baillie–PSW. Its documented number of additional Miller–Rabin tests is `reps-24`, zero for this invocation. The separate Python check regenerates the primes by trial division, validates the divisors and their positions among squarefree integers, reconstructs the candidates, and verifies the base-3 Fermat congruence independently. This extra congruence also admits pseudoprimes. [GMP primality testing](https://gmplib.org/manual/Number-Theoretic-Functions)

## Reproduce the table from the recorded raw rows

From this directory, run the following commands. The Python audit requires one row for each of the 125 indices, detects duplicates, and writes the deterministic ordered table. The raw inputs are `results.csv`, `results-*.csv` and `recovery.csv`. A temporary loss of disk space interrupted nine early row writes. The search recomputed those indices, recorded them in `recovery.csv`, then checked that all 125 rows appeared exactly once.

```sh
python3 verify.py > replay.csv
cmp witnesses.csv replay.csv
```

## Repeat the GMP search

Run the following commands in a fresh directory containing `search.c` and `verify.py`. A different machine or run can report different elapsed times. An index with no GMP hit makes the program report NO_HIT and exit with status 3. That outcome requires explicit compositeness evidence for every eligible denominator before it supports a disproof.

```sh
cc -O3 -Wall -Wextra -Werror -o search search.c -lgmp
./search 876 1000 > results.csv
python3 verify.py > witnesses.csv
```
