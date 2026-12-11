# Ranked three-coordinate CRT search (W39 generation 58)

Finite exact indexed census only; no counterexample and no proof of the full Hou–Zeng conjecture. The enclosing interval is 1,250,000,000,000,001 through 1,279,999,999,999,999. This is disjoint from the prior registered enclosing bands inspected in STATE.json, and beyond the upper bound of the earlier exhaustive progression. Isolated scout overlap cannot be excluded.

At the three earlier kernel-checked exact-three seeds, enumerate every class obtained by changing exactly three distinct odd-prime coordinates in the squarefree wheel through 37, keeping all remaining coordinates unchanged. There are 2,035,008 raw triples of changes and 2,034,968 unique resulting classes. Rank by the number of distinct shifts in the full upper-end inventory surviving all wheel primes through 37, disregarding small-prime equality solely for ranking. Keep the lowest 32,768 by (score,residue). Primary ranking uses inclusion–exclusion of three coordinate residue histograms after fixed-coordinate filtering, and audit ranking independently uses full bitmask intersection. Both selected class files are byte-identical. The best score is 103, cutoff 129. These scores are not prime representation counts.

Enumerate every feasible lift in the enclosing interval of all selected classes. Use the exact registered indices s>=2, t>=1 and odd prime p>=3. Primary builds Fibonacci/Catalan lists via recurrence, audit via fast doubling and central binomial coefficients; both include all eligible shifts and their indexed multiplicities. Primary uses bucket sieve, audit independent bit masks with small-prime equality restored separately. Deterministic bounded-input Miller–Rabin schedules differ, as do exponentiation directions, but share the 128-bit modular multiplication and driver. The Python audit reconstructs inventories, checks every selected class membership and score, all target sequences, multiplicities and witness stream equality, and direct SymPy primality enumeration of both global minimizers. It does not independently rank all two million classes or recheck every individual primality test.

All 132,394 selected integers have at least eight indexed representations. Two minimizers, 1273038864859273 and 1268000527492819, are recorded with all eight witnesses. This does not improve the prior exact-three minimum. No claim of coverage outside the selected lifts. The raw 36,912,466-byte streams per mode and class file are reconstructible; their hashes are archived instead of the raw files.

Reproduce:
```sh
g++ -O3 -std=c++20 -Wall -Wextra search.cpp -o search
./search primary rank > primary-rank.log
./search audit rank > audit-rank.log
cmp primary-classes.tsv audit-classes.tsv
for mode in primary audit; do
  for i in 0 1 2 3 4 5 6 7; do ./search "$mode" "$i" >"$mode-$i.log"; done
done
for i in 0 1 2 3 4 5 6 7; do cmp primary-$i.tsv audit-$i.tsv; done
python audit.py
```
The initial combined local run hit a time limit during audit shard 7; all other shards had completed, and the incomplete shard was discarded and rerun from scratch. A compiler misleading-indentation warning is recorded; completed audits and hashes match. No Lean check or canonical checker claimed for this finite result.
