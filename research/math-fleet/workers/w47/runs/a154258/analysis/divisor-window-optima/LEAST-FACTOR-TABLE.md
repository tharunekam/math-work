# Sharp bounds for distinct least prime factors of Fibonacci-shift residuals

For each input $n$, consider the odd integers $r=n-F_s-F_t^2≥3$ with $s,t≥2$ and at least one of $F_s,F_t$ odd. A shift bound $B$ further requires $F_s+F_t^2≤B$. For each $1≤k≤15$, the table gives the least starting input $N$ such that every $n≥N$ has $k$ different least prime factors among its allowed residuals. It also gives the least uniform shift bound that can work for all sufficiently large inputs. These two optima hold simultaneously. Parity columns use the first admissible even or odd input after that parity’s last failure.

| Required least factors | Even start | Odd start | Even shift cap | Odd shift cap | Global start | Global shift cap |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 6 | 5 | 3 | 2 | 5 | 3 |
| 2 | 8 | 7 | 5 | 4 | 7 | 5 |
| 3 | 10 | 9 | 7 | 6 | 9 | 7 |
| 4 | 14 | 15 | 11 | 14 | 14 | 14 |
| 5 | 28 | 17 | 35 | 26 | 27 | 35 |
| 6 | 34 | 33 | 93 | 98 | 33 | 98 |
| 7 | 70 | 39 | 169 | 182 | 69 | 182 |
| 8 | 70 | 63 | 449 | 258 | 69 | 449 |
| 9 | 94 | 97 | 779 | 546 | 96 | 779 |
| 10 | 422 | 177 | 1177 | 1428 | 421 | 1428 |
| 11 | 422 | 181 | 4245 | 4012 | 421 | 4245 |
| 12 | 422 | 379 | 7923 | 6934 | 421 | 7923 |
| 13 | 572 | 589 | 20749 | 28826 | 588 | 28826 |
| 14 | 936 | 1009 | 46537 | 121402 | 1008 | 121402 |
| 15 | 1072 | 1009 | 142131 | 142132 | 1071 | 142132 |

### Upper bounds and the exceptional even row

Avoidance of every prescribed family of $k-1$ nontrivial divisors forces at least $k$ different least factors. For the two parities in every row except $k=13$ on even inputs, the existing exact divisor-cover bounds give the caps above. For $k≤6$ the replay checks the cover directly on the finite prefix; the one-factor row starts with the minimum eligible shift. The prime factors may belong to composite residuals.

When $k=13$ and $n$ is even, the twelve-divisor optimum is 20825, while the least-factor optimum is 20749. Consider the 88 eligible odd shifts through 20749. Independently fixing $n$ modulo each of $3,5,7,11,13$ gives exactly 15,015 cases. Remove the shifts whose residual is divisible by one of these primes, charging each residual to its first such prime. In every case, even allowing arbitrary compatible larger prime classes, the surviving shifts cannot fit in the remaining slots within a budget of twelve least factors. The relaxed tail search exhausted 48,585 states. The separate ordered-prime search agrees. Omitting the prime 13 leaves a feasible relaxed twelve-class cover. The preceding 87 shifts have a twelve-factor obstruction at $n≡8954964994653956978659148300908346820543963980$ modulo $31610054640417607788145206291543662493274686990$.

### Sharpness and finite starts

For each precursor prefix obtain one residue class for each covering prime. Process primes below the largest covering prime in increasing order. For a missing prime choose a residue missing every unassigned shift. For a palette prime remove all unassigned shifts hit by its specified residue. The concrete CRT assignments in the table succeed, and every shift receives a prime. In the resulting progression each residual is divisible by its assigned prime and by no smaller prime, so the whole precursor takes at most $k-1$ least prime factors for arbitrarily large inputs. The individual 215- and 1,446-digit examples for $k=15$ are also archived in the dedicated fourteen-divisor packet.

Trial division on all eligible odd residuals for $0≤n≤1157$ gives the last failure in every parity row. The already established uniform caps give all remaining inputs. Whenever a prefix shift is too large to leave a residual of at least three, every permitted shift is already bounded by $n-3$. An exact unrestricted certificate at $n=1070$ and an explicit stock-Lean proof of the fifteen-factor witnesses on $1071≤n≤1157$ appear in the adjacent Lean folder.

Run `python verify-least-factor-table.py` for all CRT witnesses, finite cutoffs and the small arbitrary-cover upper bounds. Run `node verify-thirteen-even-split.mjs` for the exceptional 15,015-case upper bound. The ordered-prime relaxation and all switch-point outcomes are included as separate machine-readable records.
