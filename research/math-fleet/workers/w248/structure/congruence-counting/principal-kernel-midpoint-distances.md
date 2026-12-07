# Exact truncated projective distances in congruence fibers

For n divisible by m>2, a projective residue in the kernel has a unique representative congruent to I modulo m. List the integral projective word ball of radius ceil(C/2). Normalize the sign of each integral matrix modulo m and retain the same sign modulo n. Sort by its projection modulo m. If X and Y share a bucket, XY⁻¹ lies in the physical kernel, with word length at most |X|+|Y|. Conversely every kernel geodesic of length at most C splits into two such halfwords, since inversion preserves length. Iterating the unordered pairs and recording the product and its inverse gives exact distances through C. Identity is recorded separately. The exhaustive four-entry determinant enumeration and group-order ratio independently test the size of the fiber. Values C+1 denote strict lower bounds.

| n | m | C | Kernel size | Beyond C |
|---:|---:|---:|---:|---:|
| 1813 | 259 | 52 | 343 | 0 |
| 1813 | 37 | 52 | 115248 | 0 |
| 1813 | 49 | 52 | 50616 | 0 |
| 1922 | 961 | 52 | 6 | 3 |
| 1966 | 983 | 53 | 6 | 0 |
| 2005 | 401 | 53 | 120 | 0 |
| 2514 | 419 | 55 | 144 | 2 |
| 2670 | 1335 | 55 | 6 | 0 |
| 2670 | 267 | 55 | 720 | 0 |
| 2670 | 445 | 55 | 144 | 0 |
| 2670 | 534 | 55 | 120 | 0 |
| 2670 | 89 | 55 | 17280 | 6 |
| 2670 | 890 | 55 | 24 | 0 |
| 2811 | 937 | 55 | 24 | 0 |

In particular the projective and signed diameters at n=2670 are at least 56. Six elements of the fiber above level 89 exceed 55, including (179,890;890,1069). The smaller quotient kernels of indices 2,3,5,6,10 have no element beyond 55. The analogous lower bounds at 1922 and 2514 are 53 and 56. Every point of the 115248-element kernel at (1813,37) occurs by radius 52, consistent with the independently computed full diameter 52. Failure to find a longer point in a particular fiber imposes no upper bound on the diameter of the whole group.

Build exact-congruence-kernel-midpoints.cpp with a C++17 compiler. Its arguments are n, m, cutoff, then an optional positive flag requesting the full point list. The direct breadth-first verifier reproduces each individual distance in twelve independent small fibers. Each production JSON retains the exhaustive histogram and every point missing through its cutoff.
