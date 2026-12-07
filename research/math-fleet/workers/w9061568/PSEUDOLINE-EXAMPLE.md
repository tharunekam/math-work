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
