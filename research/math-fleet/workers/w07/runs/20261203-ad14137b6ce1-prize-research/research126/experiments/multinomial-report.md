# Numerical relaxation of the q-multinomial candidate

For each \(D\), include all distinct ordinary multinomial values \(N!/\prod_{a\in\lambda}a!\) for integer partitions \(\lambda\vdash N\), \(1\le N\le D\). Connect two different values when the largest prime divisor of their sum is at most \(y\). This is a necessary numerical relaxation of the proposed normalized q-multinomial construction when \(y=2D\). Distinct values are required in that construction. A cyclotomic factor of order at most \(2D\) that occurs in an allowed symbolic sum evaluates at 1 to either 1 or a prime at most \(2D\). Multiple partitions can have the same value and give different symbolic polynomials. Thus these numerical graphs give upper bounds on a symbolic clique when their maximum is certified. Numerical cliques alone do not establish a symbolic clique.

## Results

| \(D\) | Partitions examined | Distinct values | \(y\) | Edges | Clique size \(n\) | \(n/y\) | Prime count | Largest primitive pair sum | Status |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 12 | 271 | 167 | 12 | 2,650 | 7 | 7/12 | 5 | 36 | Exact maximum |
| 12 | 271 | 167 | 24 | 4,728 | 15 | 5/8 | 9 | 65 | Exact maximum |
| 16 | 914 | 467 | 16 | 13,406 | 10 | 5/8 | 6 | 66 | Exact maximum |
| 16 | 914 | 467 | 32 | 24,830 | 19 | 19/32 | 11 | 76 | Exact maximum |
| 20 | 2,713 | 1,329 | 20 | 74,984 | 14 | 7/10 | 8 | 65 | Exact maximum |
| 20 | 2,713 | 1,329 | 40 | 114,455 | 21 | 21/40 | 12 | 49 | Exact maximum |
| 24 | 7,337 | 3,111 | 24 | 278,418 | 15 | 5/8 | 9 | 35 | Attained, search capped |
| 24 | 7,337 | 3,111 | 48 | 485,134 | 28 | 7/12 | 15 | 100 | Attained, search capped |

The prime count for every displayed witness equals \(\pi(y)\). In each case the actual support consists of all primes through \(y\), both before and after dividing all vertices by their common gcd. The largest primitive pair sum is \(\max_{a\ne b}(a+b)/\gcd(a,b)\), computed for the displayed witness. These primitive sums never exceeded 100 in this run. These height and support observations are about the eight returned cliques, including the exhibited representatives of maximum size; alternative maximum cliques could have different invariants.

At the proposed threshold \(y=2D\), the symbolic baseline using the q-integers has \(D\) vertices. The exact maxima of the numerical relaxation leave room for at most three, three and one additional vertices at \(D=12,16,20\) respectively. For \(D=24\), the 28-vertex numerical witness yields no upper bound on the symbolic maximum. Its canonical labels contain only 18 distinct q-degrees. The candidate requires all those degrees to be distinct. Alternate labels are possible, and no search over such labels or symbolic lift was made. No asymptotic advantage or obstruction follows from the finite maxima.

One instance showing the common scaling is the maximum with \(D=20,y=40\). Its common gcd is 2,042,040. The 21 gcd-reduced vertices are

\[
315,360,420,504,560,630,720,840,1008,1260,1512,1680,1890,2016,2520,3360,3780,5040,6300,7560,10080.
\]

The pair-sum support is precisely \(\{2,3,5,7,11,13,17,19,23,29,31,37\}\). All eight original witnesses, their explicit partitions, orders, normalized values, numerical supports and actual search-state counts are in `multinomial-results.jsonl`. Each partition is the first deterministic witness at the least order representing that value.

## Arithmetic and search certificates

`multinomial-scan.py` generates every partition by choosing its parts in nonincreasing order and merges equal values. For each newly admitted vertex it tests every previous vertex. Exact trial division strips the primes up to 48 from the positive *raw sum*. A leftover integer greater than one certifies a prime factor above every tested threshold. Otherwise the largest stripped prime decides edge membership at all thresholds. A separate routine redivides every sum in each final witness using only the primes up to that row's \(y\), then repeats this check for the gcd-reduced witness. The 24th-order catalogue has 4,837,605 distinct vertex pairs.

After a deterministic greedy initialization, the exact search properly colors each candidate subgraph by building independent color classes. In reverse order, the current color index bounds the clique size available in the remaining prefix. The recursion either includes each candidate, restricts to its neighbors, and then excludes it, or prunes by this color bound or by the candidate count. Exhaustion therefore proves maximum size. A fixed limit of 25,000 expanded search states per graph was applied in advance. The six smaller-order searches exhausted. Both 24th-order searches stopped at the budget, with the sentinel visit recorded as state 25,001.

The single bounded pass exited successfully in 13.064964 seconds. Source SHA-256 `20c00bcc0ebb2a35c21764fdde492075a361761d175235b7a2ddf1c64eb63467`. Output SHA-256 `dad7f9f591c139740fa8190bb7874f8248e48f520e8313f0db843daf57630999`. The original command, UTC timestamps, runtime version, exit, standard error and both hashes are in `multinomial-receipt.json`. Running `python -B multinomial-scan.py` reproduces the deterministic eight-row result. This is a bounded computational observation, separate from the unproved integer little-o assertion.
