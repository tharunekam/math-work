# Complete exclusion of order-three Jordan type (3,2,2)

Scope: conditional regular ternary translation model, k=3, m=27, v=2187. This is not the registered existence theorem.

The single-secant fixed-direction case was excluded in 473f7ba901973dfc1b55d1c1d1279eec8df4f8dd. The double-secant case is excluded by the physical-orbit verifier order3_rank1_complete.js at ebf65ab5ccdfc035c6b5d9561f722e471b9cde77 and its immutable execution receipt 3723a7165287da873c130dd2e32922d8bef1a9c6. The remaining case, where the direction of im(T-I)^2 is short, is now also excluded. Thus no order-three linear symmetry of Jordan type (3,2,2) is possible.

Use the coordinates and local cap derivation of ORDER3-RANK1-SINGLE-SECANT-EXCLUDED.md. A projective frame in PG(2,3) is transitively permuted by its stabilizer, so in the short case a frame containing the distinguished point is equivalent under a linear map fixing that point (rescale the representative to fix h0 itself) to the frame of encodings 1,22,7,25. The map (u,k,t)->(Au,Ak,t) commutes with the symmetry. The double-secant case similarly uses the transitivity of frame permutations on the three pairs of opposite secants.

Every cell p in F3^2 contains a subset of orbit labels (f,w) in F3 x F3^2, of size at most five. A local label set has distinct w, its pair differences avoid the four fixed short directions, and any three labels with zero w sum have f sum 1. Across three distinct collinear cells, the forbidden combinations are (f sum,w sum)=(0,0) or (2,+/-d), where d is a direction vector of the line of cells. These are exact cap tests from the physical orbit formula in the earlier note.

For each of the four directions, rule out every local-domain triple of sorted sizes (5,5,3) or (5,4,4) using the cross-cell tests. If a line of cells had at least 13 labels, since each cell has at most five, it would contain one of these triples. Thus each of the twelve affine lines has at most 12 labels. There are 36 labels in the required invariant exterior cap, and each cell is on four lines. Summing gives 144 incidences, so every line has exactly 12. For a given cell with x labels, summing the four lines through it counts its own labels four times and every other label once: 48=36+3x. Hence x=4 in all nine cells.

The shears from the previous note send one chosen label in each of the cells 0,1,3 to zero. They are affinely independent and all three cells are nonempty. There are 140 four-sets containing zero. For each direction precompute all compatible ordered triples of four-sets. On any line with one singleton domain, retain only choices in the other two domains having a supporting compatible choice in the other domain. This deletes no valid cap. Repeated propagation followed by branching only on the three anchor cells rules out every normalized assignment. No assumption about the remaining six cells' domains beyond necessary compatibility is made.

## Executed independent checks, short case

Two C++ implementations were run locally: the first enumerates all 4^9 possible local choices and uses the analytic cross-cell tests; the second recursively enumerates subsets of the 27 orbit labels and constructs forbidden third labels directly from the actual six affine coordinates of pairs of orbit points, trying all nine alpha pairs. They share the support propagation procedure; the independent local and relation constructions and different domain orders give exactly the same results.

Local domain counts by size 0 through 5: 1, 27, 243, 837, 945, 81. All sizes 6 through 9 have zero candidates.
For each of the four line directions, 77,826,582 total-size-13 triples checked; zero compatible.
The ordered compatible four-set triple counts for directions 1,3,4,7 respectively are 4,623,318; 4,685,283; 4,623,318; 4,623,318.
Normalized search:
depth | visited | survive propagation
0 | 1 | 1
1 | 140 | 124
2 | 5808 | 2784
3 | 120288 | 0

Both local processes completed with zero survivors and no deferred cases. The previously published physical-orbit JavaScript verifier can reproduce the short case using node order3_rank1_complete.js short. An attempted connector-side JavaScript execution timed out and is not counted as a successful replay. The two successful C++ implementations and stdout are separately archived locally.

Combining the three fixed-direction types proves that every nontrivial linear stabilizer of this model must have order three and Jordan type (3,3,1), using the previous complete order-nine exclusion. Trivial linear stabilizers and the unrestricted root problem remain open. No new Lean checker acceptance or upstream submission is claimed.
