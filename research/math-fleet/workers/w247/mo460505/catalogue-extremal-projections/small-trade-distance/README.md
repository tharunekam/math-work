# Every changed catalogue direction design needs at least 17 replacement blocks

On the fixed labelled set of 66 directions, each of the three published 2-(66,6,1) designs is isolated from every distinct such design within a radius of 16 block replacements. A single replacement removes and inserts one six-block. The statement also applies after an arbitrary initial relabelling. In a (133,3,13) geometry each point pencil must therefore differ in at least **17 of its 143 direction blocks** from every labelled copy of every one of the three known designs. The preceding [section census](../README.md) excludes equality with a whole published pencil because it has no thirteen-direction projection with all 26 necessary section triples.

The design-theoretic conclusion applies to all alternative complete direction designs, including arbitrary asymmetric replacements. The original geometry's existence remains unresolved. For comparison, the general spectrum and the classification of the smallest volume-six-block trades are due to B. Gray and C. Ramsay, [On the spectrum of Steiner (v,k,t) trades (I)](https://combinatorialpress.com/jcmcc-articles/volume-034/on-the-spectrum-of-steiner-vkt-trades-1/). The catalogue-specific exhaustion here is independent of their classification.

## Searching everything in the radius

Suppose a different complete design exists. Write U for the original blocks lost and V for the new blocks. Every covered point pair must occur exactly once on each side. A point appearing in U consequently has the same multiplicity on both sides, since each incident block supplies five incident pairs. A point of multiplicity one would require its unique block to be identical on both sides. Thus every used point has multiplicity at least two. For a minimum positive multiplicity r and any chosen block of U, each of its six points occurs in at least r−1 other blocks. Such other blocks are distinct between the six points, so |U|≥1+6(r−1). In the stated radius only r=2 and r=3 occur.

Relabel by a catalogue automorphism so a point a of minimum multiplicity is one of 1, 2, 15, 28. The verification script directly checks the supplied permutations on every catalogue block and confirms these four representatives cover all point orbits. For r=2 select the two old blocks through a, and remove a from them. Their two disjoint five-sets must be repartitioned into two new five-sets through a. Try all 125 nonoriginal unordered partitions, choosing the member containing the first listed point as the first part. Every old pair owner required by the two new six-blocks is an obligatory member of U. For r=3 one can omit the partition step and allow all 1,144 choices of the three old blocks through the four point representatives. This relaxation includes the positive support of every actual trade of that minimum multiplicity.

Extend each anchor to every set of at most 16 catalogue blocks in which each used point occurs at least r times and a occurs exactly r times. Rows through a outside the initial pencil are forbidden. If a point is short of r occurrences, branch on a remaining block through it. Sequentially excluding earlier alternatives after each branch assigns every potential support to its first selected alternative at this branch. A block adds at most six missing point occurrences, and at most three among the fifteen noncentral points of the r=3 anchor. The search also uses the sum of the largest remaining single-block contributions, a necessary upper bound even when different blocks contribute to the same deficient point.

A set satisfying the multiplicity criterion may have valid larger supersets, so it is recorded and the search continues. If L block slots remain, a candidate new row introducing f previously unused points needs f(r−1) other row incidences to repeat them. Distinct pairs of its points cannot lie in one further row, giving the necessary bound f(r−1)≤L−1. This exhausts the larger supports as well. The code verifies all orientations once up to the stated symmetry and deduplicates surviving labelled supports.

For each candidate U, independently list all six-cliques in the graph of its covered pairs. Discard the original six-blocks contained in U. A second side V is exactly a collection of disjoint candidate pair sets covering all 15|U| pairs. The verifier searches for this exact cover and finds none.

| Catalogue | Minimum multiplicity | Anchor cases | Search nodes | Candidate supports | Largest new six-clique count | Trades |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 39000 | 407642 | 12 | 7 | 0 |
| 2 | 2 | 39000 | 443152 | 8 | 2 | 0 |
| 3 | 2 | 39000 | 457858 | 5 | 2 | 0 |
| 1 | 3 | 1144 | 87445 | 1 | 0 | 0 |
| 2 | 3 | 1144 | 89928 | 1 | 0 | 0 |
| 3 | 3 | 1144 | 91278 | 1 | 0 | 0 |

## Reproduction

The input uses the official [Denniston and Krčadinac catalogue](https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-66-6-1.des), SHA-256 `b6650e1604d2efeb0680138a2fd7e041f4ac0b83ec577e2b1a4e7da0639cce16`, in the original order of direction blocks. The parent directory's `prepare.py` reproduces the numerical input. Compile `support-search.cpp` with C++17 and optimization. Run `./support-search catalogues.txt 16 2 > output.txt` and then `./support-search catalogues.txt 16 3 >> output.txt`. Compare those bytes with `raw-16.txt`. Run `node verify.mjs output.txt` to verify the orbit reductions and every possible negative half, comparing with the committed receipt.
