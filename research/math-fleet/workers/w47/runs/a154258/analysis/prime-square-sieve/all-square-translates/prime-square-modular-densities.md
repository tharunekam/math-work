# Exact finite densities for two admissible Fibonacci menus

Each row consists of the actual admissible odd residuals listed in PrimeSquareEightFibonacci.lean or PrimeSquareNineFibonacci.lean. A prime divisor of one residual cannot divide another at a prime root above the respective threshold. The least odd covering modulus therefore needs at least as many distinct primes as residuals. For both rows the product of the smallest possible odd primes actually works.

| Input | Number of residuals | Least odd modulus | Reduced classes covering all residuals at that modulus | Least positive covering class | Least prime representative below that modulus |
| --- | ---: | ---: | ---: | ---: | ---: |
| m²+2 | 8 | 111546435 | 4096 of 36495360 | 2302 | 350869 |
| m²+5 | 9 | 3234846615 | 28672 of 1021870080 | 240221 | 380777 |

In the first row, selecting class 2302 gives fixed divisors 7,23,3,17,19,13,11,5 in the order of the displacements 78,96,112,168,180,222,240,384. In the second, class 240221 gives divisors 17,5,23,11,3,19,7,13,29 for 2,6,12,20,28,54,60,62,80.

Using every odd prime up to 997, at least 95251 per million reduced classes cover all eight residuals simultaneously, and at least 52546 per million cover all nine. The JSON contains exact numerators, denominators and occupancy histograms for seven cutoffs. These proportions translate into relative lower natural densities among prime roots by the prime number theorem for fixed moduli. The full density-one theorem as the cutoff grows is in density-one-prime-square-menus.md.

The first exact computation iterates the distribution of covered subsets when one prime is adjoined to the modulus. A separate inclusion-exclusion calculation counts roots that avoid each subset and recovers the same complete-cover totals. Enumerating CRT lifts at the minimum moduli confirms both class counts and the smallest representatives. All three computations used exact integer class counts. The standalone Python verifier replays the latter two.
