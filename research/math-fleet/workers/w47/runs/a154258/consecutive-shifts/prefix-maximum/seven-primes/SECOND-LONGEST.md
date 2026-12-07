# Classification one site below the maximum

Every 126-site block covered by seven odd primes has one of the following forms. Write b for the least prime used.

* The extremal primes {5,11,17,47,53,59,83} give starts 7 and 8.
* At the odd start b+2, each of the following three rows gives a block if and only if every member of b+D is prime. These account for every remaining block.

| Seven offsets D from b | First verified b | First interval |
|---|---:|---|
| 0, 6, 12, 18, 50, 56, 96 | 11 | 13 through 138 |
| 0, 6, 12, 32, 44, 60, 80 | 11,927 | 11,929 through 12,054 |
| 0, 6, 12, 46, 52, 84, 96 | 1,447 | 1,449 through 1,574 |

For each of the three rows, no prime modulus is exhausted by its residue set. Only 2,3,5,7 need be checked since there are seven offsets. The displayed first b is determined by exact trial division through the first realization. The complete seven-prime list in the first row is 11,17,23,29,61,67,107. Thus the sharp maximum if the prime 5 is forbidden is 126. For even first inputs when 5 is forbidden the sharp maximum is 125, attained by shifting that first block's start to 14.

The lists of maximal-mask covers have 27 entries at width 126 for even anchors and 18 for odd anchors. The exclusive-coordinate tests use the same uniform three-way argument as the width-127 classification. For each of the 45 covers the square and ordinary tests fail, leaving only rectangle anchors. Enumerating the surviving same-parity assignments, checking the covered sites, and removing duplicate tuples produces 27 and 18 genuine anchor tuples. Among the even anchors there are three admissible tuples, one tuple whose only prime realization starts at 7, and 23 tuples with no realization. Among the odd anchors the sole prime realization starts at 8. For each surviving tuple, direct coverage in the rectangle proves sufficiency for every translation satisfying the indicated primality constraints.

At width 125 with odd anchors, the 29 maximal-mask covers again have no unbounded exclusive-coordinate cases. Their only realizable tuples are the four even-anchor width-126 tuples shifted by 1. Consequently **every even-start 125-site seven-prime block extends one site to its left** with the same seven primes. The admitted rows may have further prime realizations. Infinitely many 126-site blocks exist exactly when at least one of these three explicit prime septuplets has infinitely many translates consisting entirely of primes.

To replay, run the existing winning-cover enumerator at (126,0), (126,1), or (125,1), and pass the resulting JSON to classify_prime_covers.py. A null value of q in the classified output denotes an admissible septuplet and first_realization is an example (the remaining translates are governed by the displayed primality criterion).
