# A396018: two corrected table entries and the next computational term

A396018 records the least positive start for which the product of five consecutive integers has exactly a prescribed number of distinct prime factors. The December 2, 2026 source table gives 46,024,744 at index 21 and 49,481,506 at index 22. Explicit factorizations give smaller starts for both. Exhaustive computation gives the following minima. [OEIS entry](https://oeis.org/A396018) · [Source table](https://oeis.org/A396018/b396018.txt)

| Number of distinct primes | First start in the scan | Verification |
|---:|---:|---|
| 21 | 14,086,369 | Two independent sieves and exact factorizations |
| 22 | 30,004,741 | Two independent sieves and exact factorizations |
| 27 | 7,319,328,937 | Segmented sieve from 1 and exact factorizations |

A segmentation pass covered every start through 12,000,000,000 inclusive. A separately implemented sieve agreed through 75,000,000. All observed first occurrences increase. The conjecture that they increase for every index remains open here. The source table downloaded on December 2 had SHA-256 `b418475d920cc2c669da6b7cb2f99907a12ac5e0b7c2cf9d5e3db7c670e77e0c`.

## Reproduction

The short command below checks the witnesses using trial division and multiplies every listed prime power back to its original integer. These checks alone already disprove the two larger tabulated minima. The lower bound for each minimum comes from the exhaustive sieve.

```sh
python3 verify.py
```

Run the following commands from this directory with GNU C++17, Python 3.8 or newer, and standard shell utilities. The small comparison covers both published discrepancies.

```sh
g++ -std=c++17 -O3 a396018-sieve.cpp -o sieve
g++ -std=c++17 -O3 a396018-crosscheck.cpp -o crosscheck
./sieve 75000000 > segmented-small.txt
./crosscheck 75000000 > independent-small.txt
diff -u segmented-small.txt independent-small.txt
```

The full replay checks the saved first occurrences for every observed index, including 27. The extra four integers at the end of each segment complete its last five-integer window. Both command-line limits specify inclusive starting integers.

```sh
./sieve 5000000000 > first-range.txt
./sieve 12000000000 5000000001 > second-range.txt
python3 verify.py first-range.txt second-range.txt
```

## Why the count works

Let $\omega(t)$ count the distinct prime divisors of $t$. A prime dividing two of five consecutive integers also divides their difference, so it must be 2 or 3. Each occurs at least once in the block. Sum the five values of $\omega$, then subtract one fewer than the number of multiples of 2 and one fewer than the number of multiples of 3. This gives the distinct prime count of the product without constructing the product.

The segmented sieve removes powers of 2, strikes every multiple of each relevant odd prime, and counts each such prime once. After all odd primes through the square root of the largest number in the block have been processed, any remaining factor greater than 1 is prime. For repeated odd factors it divides via the prime's inverse modulo $2^{64}$. If $u$ is the wrapped product of the residue with that inverse, the prime divides the residue exactly when $u\le\lfloor(2^{64}-1)/p\rfloor$. In that case $u$ is the ordinary quotient. The independent sieve increments every multiple once per discovered prime and uses ordinary integer division when counting occurrences of 2 and 3.

The JSON record contains all observed first occurrences, the three five-integer factorizations, the scan bounds and source hashes. The manifest lists SHA-256 for each payload file.

The `outputs` directory preserves the raw first-occurrence records emitted by the original runs. Compare a new run against these files or check their merger directly with `python3 verify.py outputs/first-range.txt outputs/second-range.txt`.
