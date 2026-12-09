# Smaller arithmetic certificate for the same three boundary lines

The common-modulus sieve gives h < (k+1)M. Substituting this bound directly for N shrinks the finite gap range to 1,484 valid pairs. The original 3,944-case submission remains in its normal proofs directory. The alternate data reuse exactly its witnesses for the retained pairs, including all 51 marked and 19 homogeneous exceptions.

| Least missing prime | N | Gap cutoff, exclusive | Encoded positions | Valid diagonal pairs |
|---:|---:|---:|---:|---:|
| 3 | 2 | 108 | 324 | 206 |
| 5 | 6 | 700 | 702 | 558 |
| 7 | 12 | 2548 | 510 | 435 |
| 11 | 18 | 9196 | 264 | 240 |
| 13 | 24 | 16900 | 45 | 39 |
| 17 | 30 | 35836 | 9 | 6 |
| 19 | 150 | 218044 | 3 | 0 |
| 23 | 1050 | 2223916 | 3 | 0 |

The packed certificate supplies blocks of at most 24 rows. Each block is proved independently by the kernel. Adjacent blocks are combined by a range lemma. The two largest small primes require no positive-gap witness because the product of preceding odd primes already exceeds the cutoff.
