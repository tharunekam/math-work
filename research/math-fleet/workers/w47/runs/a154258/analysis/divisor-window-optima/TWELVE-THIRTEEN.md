# Exact shift bounds for twelve and thirteen prescribed divisors

For each row, every input of the indicated parity at or above the listed starting input has an eligible Fibonacci shift giving an odd residual of at least three that avoids all the prescribed divisors. Each divisor can be any integer greater than one. A shift is eligible when it equals the sum of a Fibonacci number and a squared Fibonacci number, both indices at least two, with at least one of the two Fibonacci numbers odd.

| Divisors | Input parity | Starting input | Least possible uniform shift bound | Shifts through the bound | Exhaustive search states |
|---:|:---|---:|---:|---:|---:|
| 12 | even | 842 | 20,825 | 91 | 44,524 |
| 12 | odd | 589 | 28,826 | 95 | 24,230 |
| 13 | even | 936 | 46,537 | 105 | 102,826 |
| 13 | odd | 1,009 | 121,402 | 121 | 148,956 |

The proof and the two searches use the congruence-class reduction in OPTIMAL-DIVISOR-WINDOWS.md. The universal search factors each positive difference between two shifts and inserts the complete resulting residue class under its odd prime modulus. It then branches over at most one chosen residue for each prime and charges each remaining singleton one slot. Every branch closes by exhaustion or by the sum of upper bounds for how many points the remaining slots can cover. Integer bitsets store the selected sets. The implementation compares the full sets in the memo table.

Explicit Chinese-remainder progressions cover all eligible smaller shifts and establish minimality of each shift bound, even at arbitrarily large inputs. The finite check sieves all prime factors of every positive residual through the shift bound plus two. Every residual that is itself prime forces its own prime in any cover. On the uncovered residuals, branching on every prime factor of one selected residual exhausts the possible covers. Each final negative example includes the actual divisors. At these failing inputs every shift that gives a residual of at least three already lies below the displayed bound.

The complete certificates include the selected prime residue classes, the CRT progression, a witness cover for the last failing input and all exceptional successful inputs before that failure. The C++ exhaustions independently reproduce the preceding four optima for ten and eleven divisors.

To replay the published cases from the directory containing the verifier scripts, run the following commands.

```sh
g++ -std=c++20 -O3 compatible-cover.cpp -o /tmp/compatible-cover
g++ -std=c++20 -O3 check-finite-divisor-windows.cpp -o /tmp/finite-windows
python3 search-optimal-windows.py /tmp/compatible-cover /tmp/optima.json 10 13
python3 verify-large-windows.py /tmp/finite-windows /tmp/optima.json /tmp/cutoffs.json
```
