# Minimum order of a square tiled with distinct 1-by-2 domino shapes

The exact enumeration gives no square with at most eight pairwise different domino scales, over positive real scales of any size. Nine tiles suffice. The accompanying receipt includes the 36-square and its scales 1, 2, 3, 4, 7, 8, 9, 10 and 18. This is a computational proof for the domino restriction. The general consecutive-oblong existence question remains open.

## The finite network model

Scale the square to height and width one. Sort every horizontal tile-edge height, including the two boundary levels. Each rectangle is a directed edge from its lower level to its upper level. Assign it conductance twice its width divided by its height, which is either 1 or 4. Its current is then twice its width. At each internal level the total incoming width equals the total outgoing width, by comparing horizontal cuts immediately below and above the level. Tiles crossing both cuts cancel. The total current at the top boundary is two, so the effective conductance is exactly two.

Every internal vertex receives and sends a positive number of edges. Each level after the bottom needs an incoming edge, so n tiles give at most n+1 levels. Between a fixed pair of levels there are at most two tiles. Three would repeat an orientation and hence a short side. A pair on the same two levels must have the two different conductances. Its order within the pair does not affect any equation or any tile size.

The enumerator visits every ordered level count and every multiset of forward edges satisfying those degree and multiplicity bounds. It imposes no planarity or horizontal-placement restrictions. Therefore exhausting this larger class suffices for nonexistence. A surviving network would require a separate horizontal-placement check.

## Exact arithmetic

Ground the bottom and let L denote the weighted Laplacian restricted to the other levels, ordered with the top last. Every internal vertex is connected by directed paths to a boundary. The interior block of L is positive definite. The determinant of the matrix obtained by subtracting two from the top diagonal entry of L is zero precisely when the effective conductance is two, by its Schur complement. All allowed edge conductances are congruent to one modulo three. If the all-one determinant is nonzero modulo three, every orientation of that multigraph is excluded. The remaining orientations are checked by integer fraction-free elimination; every division is tested for exactness.

For an admissible determinant, impose bottom potential zero and top potential one and recover all interior potentials by Cramer's rule. Reject coincident or misordered levels. The short side of an edge is half the potential difference if its conductance is one, and the entire difference if its conductance is four. The numerator comparison for short-side distinctness is exact. The receipt counts every graph and every remaining orientation class by number of edges. The independently enumerated upper-triangle edge multisets reproduce all graph counts through six edges. The nine-tile coordinate control reconstructs its complete list of primitive scales.

This result concerns only the pairing construction for mo-314229. Its lower bound does not discharge a registered existential hypothesis. The count has not been formalized in Lean.
