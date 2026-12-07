# Exact rotated cusp census through radius 37

For every n≥1341 and 37≤k≤j≤k+1 with 200j≤93n, fix the relative sign of the two exponents and interchange their order if necessary. The packet computes the minimum projective right distance between the specified translation and the left rotation of the other, truncated at the indicated radius. These arithmetic distances concern the stated cusp powers; the extra condition that their negative lifts be terminal is a separate geometric test.

Every terminal split at these levels satisfies k≥37. The volume of a signed ball of radius 38 is at most 4F₄₂−12=1,071,657,172, while the group order is at least n³/2>1,205,747,410. The latter bound follows from the telescoping product of 1−1/j² over all integers j≥2 and the standard exact group order. Since a split has D≤k+2, k≤36 is impossible. The upper bound 93n/200 and adjacency of split exponents come from the signed cusp theorems.

For an integral lift (a,b,c,d) of T^(−i) S T^h, projective normalization requires c≡1 mod n. When |c|=1 the integral cost bound |a|+|d|−1 is already at least 73. Otherwise every possible n≥1341 divides |c|−1 or |c|+1. Read the centered exponents from −a and d after sign normalization. Simultaneously changing their signs preserves relative sign and distance. The determinant fixes the remaining entry. The enumeration tests both possible orders. It verifies the integral ball cardinality 2F_(r+4)−6 against its first-sphere traversal.

| Radius | Integral projective ball | Maximum bottom entry | Divisor tests | Distinct tagged cases | Levels |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 33 | 48,315,628 | 16,897 | 57,505,862 | 65,397 | 4,260 |
| 35 | 126,491,966 | 31,056 | 266,108,820 | 216,114 | 8,124 |
| 37 | 331,160,276 | 55,807 | 1,051,881,888 | 629,086 | 14,425 |

The JSON records each by-distance count, the number of bytes and SHA-256 digest of every complete raw output. Compile `g++ -std=c++17 -O3 exact-rotated-split-matrices.cpp -o rot-split` and run `./rot-split 37 1341 37`. The other two radii use the same command with a different first argument. For the small full-group calibration, run `./rot-split 14 25 8` and `node verify-small-rotated-split-matrices.cjs calibration-rotated-14.json`. A literal breadth-first search checks all 1,614 control distances, of which precisely 35 meet the radius cutoff.
