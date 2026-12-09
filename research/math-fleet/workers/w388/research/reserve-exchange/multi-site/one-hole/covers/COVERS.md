# Cover lengths obtained by moving a single uncovered site

| Prime cutoff | Number of primes | Consecutive covered sites | Uncovered endpoints | Total incidences | Sites covered once |
|---:|---:|---:|---|---:|---:|
| 128257 | 12007 | 850009 | 0 and 850010 | 2318559 | 211863 |
| 128959 | 12070 | 855021 | 0 and 855022 | 2332671 | 212949 |

Each vector lists one normalized residue for each prime in increasing order. An integer is covered when it has the indicated residue at any listed prime. CRT translates the assignment to a literal run of consecutive integers each sharing a prime factor with the corresponding primorial. In the registered Erdős 687(i) normalization this proves Y(128257)≥850009 and Y(128959)≥855021.

The search began with the earlier two reserve-exchange assignments. It included one exterior endpoint, maintained that interval with one temporary hole, and moved rows with one private site onto the hole. Whenever a redundant row appeared it completed the interval, then both boundary directions were scanned to the next actual survivors. The four arithmetic declarations and the two-row classification in the parent directory describe this one-hole transition.

A separate full arithmetic check regenerated the primes by trial division and marked every residue incidence on each closed interval. The hashes and counts are in verified.json. The standalone verify.py independently repeats the full calculation. These larger vectors are integer certificates; the previously requested stock Lean replay concerns the earlier named bounds rather than these new vectors.
