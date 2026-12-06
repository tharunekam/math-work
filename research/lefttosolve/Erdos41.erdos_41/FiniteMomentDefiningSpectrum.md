# Exact defining-set spectra for the first seven prime fields

An exhaustive computation determines every deletion-resilience histogram for every subset of the prime-field cubic moment curve for p=5,7,11,13,17,19,23. Here a seed defines the curve if it blocks the addition of every ambient point outside the original curve. The table records minimum cardinalities of seeds that still define the curve after every deletion of at most t points. A dash means that even the entire curve fails that erasure requirement.

| p | t=0 | t=1 | t=2 | t=3 | t=4 | t=5 | Minimum ordinary seeds |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 5 | – | – | – | – | – | 1 |
| 7 | 7 | – | – | – | – | – | 1 |
| 11 | 10 | 11 | – | – | – | – | 11 |
| 13 | 11 | 12 | 13 | – | – | – | 78 |
| 17 | 13 | 15 | 16 | 17 | – | – | 2,108 |
| 19 | 14 | 15 | 17 | 18 | 19 | – | 7,695 |
| 23 | 15 | 17 | 19 | 21 | 22 | 23 | 506 |

At p=23, every minimum defining set is affinely equivalent in the parameter to

    {0,1,2,3,6,7,8,9,10,11,12,13,15,16,19}.

Indeed all 23·22 affine images of this example differ, and the exhaustive count is 506.

The [C++ enumerator](moment_defining_spectrum.cpp) computes the exact obstruction masks for each outsider. Relative to a nonempty old seed, every collision after inserting w is equivalent to one of jw∈3F−(3−j)F for j=1,2,3, with the indicated numbers of terms. A collision with old occurrences of w on both sides can be cancelled and then padded on both sides by the same old point to restore length three. Conversely every such equation with w outside G gives distinct three-multisets. The program attaches each obstruction to its old parameter support and uses the Boolean-lattice subset transform to test every seed.

The automorphisms induced by affine changes of parameter preserve three-sum equality. They are doubly transitive, so one can restrict to seeds containing 0 and 1, multiply each count of k-site seeds by p(p−1)/(k(k−1)), and recover the total. For an individual seed the fewest erasures allowing an outsider equals zero if the seed is not defining, otherwise one plus the least such value among its single-site deletions. The program renormalizes when 0 or 1 is deleted and evaluates in increasing order of cardinality. Each recorded cardinality sum was checked against the binomial coefficient.

A [second implementation](moment_defining_direct.js) visits every unnormalized seed at p≤13, directly enumerating the ordered roles of all repeated three-term sums after each outsider insertion. It uses neither the signed support transform nor affine symmetry. All histograms agreed exactly through p=13. The [machine receipt](receipts/moment-defining-spectrum.json) records both source hashes, commands, all counts, and an example mask for each nonempty class. The computations complement the [asymptotic erasure spectrum](MomentErasureSpectrum.md).
