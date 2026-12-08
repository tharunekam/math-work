# Sharp extensions of maximum gaps at ranks 41 through 43

For a squarefree modulus with exactly $k$ prime factors, consider a greatest possible gap among all moduli of that rank. Keep its entire congruence pattern and adjoin $s$ distinct new primes, choosing their residues freely. The table gives the largest possible new consecutive-unit gap whose interior meets the original open gap. The maximum in each cell is attained.

| Original rank | Original width | Add one | Add two | Add three |
|---:|---:|---:|---:|---:|
| 41 | 566 | 574 | 582 | 590 |
| 42 | 588 | 592 | 600 | |
| 43 | 610 | 612 | | |

At rank 41 the third width is 588 for orientations 0 and 2 and 590 for orientations 1 and 3. All other entries are independent of the choice of orientation. The second and third columns can involve primes servicing two positions. For example, a rank-41 gap has endpoint difference $566=2\cdot283$ and the free label 283 can cover both endpoints simultaneously when its residue is chosen there.

## Finite calculation

The earlier [rank maximizer census](../rank-maximizer-census/physical-starts.json) supplies four complete fixed orientations at rank 41, four at rank 42 and two at rank 43. Every orientation has its full prime list fixed. Primes in the old list remain fixed throughout. Enumerate old units beginning with the left endpoint and moving left, and with the right endpoint and moving right. On each side stop as soon as the prefix cannot be erased by $s$ new labels, even with unrestricted exterior endpoints. This proves that the new surviving endpoint on that side is among the stored positions.

For each candidate pair of surviving endpoints, all old units strictly between them must be erased. A class covering two or more of these positions has prime modulus dividing some nonzero pair difference. Factor all those differences, omit the old labels, and enumerate residues that cover two positions and spare both endpoints. Try at most one such residue per prime. If at most as many positions remain as there are free labels, choose a distinct prime larger than the entire window for each. Any unused labels may choose residues outside the finite window. These choices are compatible by the Chinese remainder theorem and preserve both endpoints. Conversely, taking all classes in a successful cover that kill at least two positions, and then filling its singletons, appears in this enumeration. Thus the endpoint and width maximization is exact. The raw certificate gives achieving residues or freely labelled singleton offsets for every maximizing endpoint pair and both finite stopping prefixes.

## Consequences for a width of at least 616

Delete any one, two or three of the 44 prime rows from a gap of width at least 616. The interior of the original width-616-or-greater gap contains no point in the interior of a maximum gap of the resulting rank 43, 42 or 41 pattern. In fact, the endpoints of the final gap are units of the lower-rank pattern as well, so if its interior meets any lower-rank gap it contains the whole open lower-rank gap. Restoring the deleted rows in their actual residues would contradict the corresponding table entry for a lower-rank maximum.

In the notation of the [full-period law](four-level-repetition-law.md), suppose a unit start has exactly $j$ surviving offsets in $[1,615]$ after only $44-j$ labels. For $1\le t\le\min(j,3)$, retain any $t$ survivors and cover the other $j-t$ separately with new large primes, while sparing the start and the chosen survivors. Covering the remaining $t$ likewise gives a gap from the start to at least 616. Write $0=h_0<h_1<\cdots<h_t<h_{t+1}=616$ for the start, retained sites and truncation boundary. Every $h_{i+1}-h_i$ is at most 608, 586 or 564 for $t=1,2,3$, respectively. The last difference is a lower bound on the true distance to the next lower-rank unit. The exclusion of maximum-width gaps just proved, and the even parity of these distances, give the stated improvements. In particular all retained pairs are separated by at most 586, the second smallest survivor is at least 30, and the third smallest is at least 52 when those order statistics exist. The same inequalities hold after reflecting the interval.
