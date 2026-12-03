# Exact odd-input test for Sun's A154258 conjecture

On 2026-12-03 the program found an admissible representation for every odd integer n with 30,000,000 < n <= 10,000,000,000. This covers 4,985,000,000 integers in two contiguous runs. It is finite computational evidence, with no assertion about larger inputs or a complete proof. The weaker trillion-input test reported by Sun did not impose the additional odd-Fibonacci requirement on odd n; no claim of chronology or literature-wide priority is made here.

| Inclusive requested range | Odd integers | Represented | Uncovered | Distinct candidate sums at upper bound | Elapsed seconds |
| --- | ---: | ---: | ---: | ---: | ---: |
| 30,000,001 through 1,000,000,000 | 485,000,000 | 485,000,000 | 0 | 417 | 2.36489 |
| 1,000,000,001 through 10,000,000,000 | 4,500,000,000 | 4,500,000,000 | 0 | 495 | 24.5183 |

For odd n and odd prime p, the two positive Fibonacci summands F_s and F_t^2 have the same parity. The condition that at least one is odd then requires both to be odd. The search enumerates F_2=1,F_3=2,... through the upper bound (1 occurs once), retains the odd values, and enumerates every ordered pair s,t with F_s+F_t^2 <= high-3. Equal indices are allowed. Distinct pairs giving the same sum can share one test for existence. Lower inputs are safe because an inadmissibly large offset cannot point to an odd prime below the input.

The segmented sieve stores bit i for the odd integer 2i+1. It sets 1 to composite and removes all odd multiples of every odd prime p<=sqrt(high), starting at p^2. If n=2i+1 and the candidate sum is 2d, n-2d is an odd prime exactly when sieve bit i-d is set, with negative positions defined to be zero. For up to 64 successive i, the search clears the corresponding live bits with that shifted prime bitset. It stops once all 64 inputs have witnesses or all admissible sums have been tried. It masks the final partial word to the requested interval and records individual newly covered targets by popcount. The zero count of uncovered integers was obtained separately for each interval.

Before the larger runs, `audit.py` independently enumerated Fibonacci indices from F_0, tested the original parity disjunction and applied direct trial division to each candidate difference. Its exact first valid sum and matching prime agreed with the C++ witness list on 1,433 individual inputs. `explain.py` separately used trial division to enumerate all representations of the two inputs attaining the latest first-sum rank in the respective runs. They have 12 and 18 valid index pairs, respectively. Neither count is a minimum over an interval.

Build and reproduce in the directory containing the source files:

```
g++ -O3 -march=native -std=c++20 -Wall -Wextra -Wpedantic -o search search.cpp
python audit.py
./search 30000001 1000000000
./search 1000000001 10000000000
python explain.py 786460885 7369247801
```

The search source SHA-256 is `edba181bd1b231ae4bcfb64f267ff1e792ccf2e501c5a7e712489f219b5816dd`. Each JSON receipt states the source and executable hashes, exact arguments, compiler, crosscheck hashes, output hash and counts. Receipt SHA-256 values are `b713366680fa78c3b61302ab2a0a43a887d7cd1d4dbcaf028ab614aa6f56f5e7` for the first interval and `3b94b23aa992779151ea015d91fc48421ed6227da0ef606dc793c5f69a72dfcf` for the second.

Source for the conjecture and the author's reports: Zhi-Wei Sun, *Mixed sums of primes and other terms*, Conjecture 3.1(i), Remarks 3.2 and 3.4, https://arxiv.org/abs/0901.3075 . Separate program review is recorded by the reviewer, if available. The interval evidence has no Lean proof or official checker verdict for the full conjecture.
