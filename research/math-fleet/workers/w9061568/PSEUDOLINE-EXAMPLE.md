# A five-free pseudoline arrangement with quadratically many fourfold vertices

For each integer k≥1 there is an arrangement of N=28k+4 pseudolines in the real projective plane with no vertex of multiplicity five or more and exactly

    t₄ = 28k²+8k+1 = (N²+12)/28

fourfold vertices. A pseudoline here is a noncontractible simple closed curve; every pair in the arrangement crosses exactly once. The construction shows concretely where the straight-line hypothesis enters the real-plane problem.

## The affine part

Start with the lines x=i and y=j for −3k≤i,j≤3k, together with the two diagonal families x+y=s and y−x=t for −4k≤s,t≤4k. There are two families of 6k+1 lines and two of 8k+1, hence 28k+4 in all. Any affine intersection contains at most one line from each family. Four lines meet precisely at integer grid points (i,j) with both |i+j|≤4k and |i−j|≤4k. Those two conditions are equivalent to |i|+|j|≤4k.

The ambient square has (6k+1)² lattice points. In a removed corner put u=3k−|i|, v=3k−|j|. The failure condition is u+v≤2k−1, giving k(2k+1) positions in each of the four disjoint corners. Subtracting the four corner counts gives 28k²+8k+1. The identity 28t₄=N²+12 is exact.

## Separating the four pencils at infinity

In the original projective line arrangement each direction family has a common point at infinity. Take four disjoint disks around these four points, disjoint from all lines outside the corresponding pencil and all finite intersections. On each disk boundary the endpoints of every pair of strands alternate. Replace the local pencil by a disk wiring with the same boundary endpoints and only simple pairwise crossings. To construct one, move the boundary endpoints around a circle without changing their cyclic order until straight chords between paired endpoints have no triple concurrence. Such a choice exists because finitely many concurrence conditions can be avoided by arbitrarily small perturbations. Each pair of chords still crosses exactly once because their endpoints alternate. Extend an inverse boundary homeomorphism over the disk to reproduce the prescribed endpoints.

All original finite intersections survive. Two pseudolines of the same pencil now cross exactly once inside their own disk. Two pseudolines of different pencils retain their unique original intersection outside the disks. Replacing a strand by an arc with the same endpoints in a disk preserves the simplicity and homotopy class of each whole projective line. All new vertices are double and the displayed fourfold count remains exact.

## Why this family cannot be straightened

Even for k=1 the grid on −2≤i,j≤2 contains five rows, five columns and both directions of every three-mark diagonal. Its 25 marked points are distinct. In any straight projective realization the five row lines would be concurrent by the elementary five-by-five theorem. In the constructed arrangement those five pseudolines meet pairwise in separate double crossings. Thus this obstruction distinguishes straight projective realizability from these pseudoline arrangements and prevents their use as real counterexamples. See [ELEMENTARY-GRID.md](ELEMENTARY-GRID.md).

Direct enumeration of the integer conditions gives the following small checks.

| k | N | fourfold vertices |
| ---: | ---: | ---: |
| 1 | 32 | 37 |
| 2 | 60 | 129 |
| 3 | 88 | 277 |
| 4 | 116 | 481 |
| 5 | 144 | 741 |
| 8 | 228 | 1857 |
| 16 | 452 | 7297 |
| 32 | 900 | 28929 |

## Positive density even after removing every regular triangle

Keep precisely the fourfold grid vertices with i+j even. At every other fourfold vertex choose a small disjoint disk and separate its four-way crossing into six ordinary crossings using the preceding disk construction. Every pseudoline is still simple; each pair still meets exactly once. Along each affected strand the original vertex is replaced by three simple vertices.

There are exactly 14k²+6k+1 surviving fourfold vertices. For a fixed i, the eligible j range from −hᵢ to hᵢ, with hᵢ=min(3k,4k−|i|). The excess of even i+j over odd in that column is (−1)^(i+hᵢ). The central columns |i|≤k contribute a total of one; each of the 4k remaining columns contributes one. The difference is 4k+1, and the total before separation was 28k²+8k+1. Thus

    t₄ = (N² + 4N + 24)/56.

No arrangement edge has two surviving fourfold endpoints. Along horizontal and vertical lines two such lattice marks are separated by at least one intervening integer coordinate crossing. Along a diagonal a half-integer point strictly between successive integer marks meets a line of the other diagonal family: the corresponding intercept is an integer strictly between the two endpoint intercepts, both in [−4k,4k]. Both coordinates there are half-integers, so this crossing is double. The arc in the opposite direction that passes through an infinity disk also contains simple crossings. Local separation of discarded marks preserves every required intervening vertex. In particular, the arrangement has no triangle with multiplicities (2,4,4), even though t₄/N² tends to 1/56.

There is also a version for any prescribed finite graph distance R≥1. After separating the four pencils at infinity and before thinning the remaining fourfold vertices, the graph of **all** vertices and edges has maximum degree eight. Choose a fourfold vertex, remove all candidate fourfolds at distance at most R from it, and repeat. Each choice removes at most Vᵣ=1+8(1+7+⋯+7^(R−1)) candidates. Keep the chosen vertices and resolve the other fourfolds into ordinary crossings. The resulting arrangement has at least (N²+12)/(28 Vᵣ) fourfold vertices, and any two are at graph distance greater than R. Indeed contracting each replacement disk's internal crossing graph to its old vertex sends every new path to an old walk of at most the same length. For fixed R the resulting fourfold density is positive.

These examples satisfy the absence of the regular square patches used by the real-plane count, even at positive density. The stronger obstruction in a straight realization concerns collinear marked arrays that can be far apart on their lines. The examples give no straight-line counterexample to Erdős 101.
