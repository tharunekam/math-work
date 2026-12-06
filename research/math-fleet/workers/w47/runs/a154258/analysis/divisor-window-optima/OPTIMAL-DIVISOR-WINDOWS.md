# Optimal Fibonacci-shift bounds for avoiding six through eleven divisors

Write a shift as $h=F_s+F_t^2$ with $s,t\ge2$ and at least one of $F_s,F_t$ odd. Seek $h$ for which $n-h$ is odd, at least three, and indivisible by each of $m$ prescribed integers greater than one. The integers may repeat and may be composite. Both the input cutoffs and shift bounds below are sharp within the indicated parity.

| Number of divisors | Input parity | Every input from | Smallest uniform upper bound for $h$ | Last failing input |
|---:|:---|---:|---:|---:|
| 6 | even | 70 | 169 | 68 |
| 6 | odd | 39 | 182 | 37 |
| 7 | even | 70 | 449 | 68 |
| 7 | odd | 93 | 258 | 91 |
| 8 | even | 100 | 779 | 98 |
| 8 | odd | 97 | 546 | 95 |
| 9 | even | 422 | 1,177 | 420 |
| 9 | odd | 177 | 1,428 | 175 |
| 10 | even | 422 | 4,245 | 420 |
| 10 | odd | 337 | 4,012 | 335 |
| 11 | even | 422 | 7,923 | 420 |
| 11 | odd | 379 | 6,934 | 377 |

For example every even $n\ge70$ admits an eligible $h\le449$ avoiding all seven divisors. At $n=68$, the six primes $3,5,41,43,59,61$ already divide every eligible positive odd residual. At arbitrarily large even inputs, seven specified primes divide every eligible odd residual with $h<449$. No increase to the starting input permits a smaller uniform shift bound.

## Reduction to finite sets of residues

For fixed input parity, collect all eligible shifts of opposite parity up to the proposed bound. For $n\ge B+3$, each collected shift gives an odd residual of at least three. If all residuals were hit, discard even prescribed divisors, which cannot divide an odd number. Choose one prime factor of each remaining divisor. The shifts would then be covered by at most $m$ odd prime residue classes $h\equiv n\pmod p$. A given prime contributes at most one class, since the residue must agree with $n$.

A prime class containing two different shifts has prime modulus no larger than their difference. Enumerate every multi-element class by factoring these finite differences, or by testing the primes up to the diameter. A class covering at most one point can be charged as one singleton. Conversely any set of singleton choices can be realized by distinct new primes larger than the diameter and by prescribing $n$ in the corresponding classes. The Chinese remainder theorem includes either input parity because every prime here is odd.

The verifier groups the multi-element classes by prime. For each prime it considers each possible residue and the option of leaving that prime unused. At any stage one slot can cover one leftover singleton. Any given prime contributes at most the size of its largest remaining class minus one additional point beyond that singleton allowance. Thus a node can be discarded if the sum of the largest remaining gains for the available number of slots is less than the number of uncovered points minus those slots. This is an integer upper bound that allows overlaps to be counted multiple times. It never understates the coverage still possible.

The first four searches examined 56, 71, 162 and 175 states. Their shift sets contained 22, 22, 32 and 27 points. A second exact implementation branched on an uncovered shift and every possible covering class, including a singleton. Its four successful exhaustions visited 488, 423, 7,888 and 4,545 states.

## Sharpness at arbitrarily large inputs

The following congruence classes of inputs block every eligible shift strictly below the proposed bound. Each progression includes the required parity. For a pair ($p,r$), the prescribed divisor is $p$, and the input and the blocked shift both have residue $r$ modulo $p$.

| Divisors | Input parity | Classes ($p,r$) | One progression of obstructing inputs |
|---:|:---|:---|:---|
| 6 | even | (3,2), (5,3), (7,4), (17,9), (29,27), (31,7) | $1,437,818\bmod 3,209,430$ |
| 6 | odd | (7,2), (3,1), (5,1), (11,3), (13,12), (19,3) | $194,791\bmod570,570$ |
| 7 | even | (3,0), (79,11), (5,0), (13,4), (127,59), (7,0), (47,20) | $68,886,510\bmod1,287,334,230$ |
| 7 | odd | (3,2), (5,0), (17,12), (7,4), (19,3), (29,6), (103,28) | $148,859,645\bmod202,608,210$ |

For $n<B+3$, the verifier forms every eligible positive odd residual, chooses one uncovered residual, and recursively tests each of its prime factors. Any family hitting that residual with an integer greater than one must hit it with a prime divisor. Exhausting those choices decides whether a cover of the allowed size exists. The largest failures are in the table. Any shift yielding a residual at least three at a failing input already lies below its numerical input bound, so no larger shift cap could repair the failure.

For eight through eleven divisors the exact endpoints and infinite lower-bound progressions are as follows. The verifier lists the individual prime classes for each progression and checks their coverage of the whole preceding shift set.

| Divisors | Input parity | Shifts through the optimal bound | Universal search states | Progression of smaller-bound obstructions |
|---:|:---|---:|---:|:---|
| 8 | even | 38 | 612 | 1,254,855,840 modulo 3,963,367,590 |
| 8 | odd | 38 | 631 | 10,090,736,627 modulo 21,781,073,370 |
| 9 | even | 45 | 2,007 | 499,075,098,638 modulo 1,098,547,344,510 |
| 9 | odd | 45 | 2,327 | 308,096,550,887 modulo 566,420,544,690 |
| 10 | even | 64 | 2,852 | 2,633,252,938,448 modulo 2,720,171,363,910 |
| 10 | odd | 60 | 5,447 | 6,291,863,817,561 modulo 59,765,121,345,930 |
| 11 | even | 70 | 13,762 | 1,918,722,318,483,260 modulo 2,192,392,306,914,810 |
| 11 | odd | 69 | 9,890 | 1,838,629,063,689,201 modulo 2,863,273,375,132,170 |

The exact verifier is `optimal-divisor-windows.py`. Its output also lists all exceptional successes before each parity cutoff. All existence and sharpness calculations use ordinary integer arithmetic.
