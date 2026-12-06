# Exact polynomial transfer for arbitrary fixed inner distance bands

For n ordered sites prescribe arbitrary nonnegative integer weights w1,...,wR on the first R distances. Beyond R the weights are their distances, and the diagonal is zero. Delete any equal number of rows and columns using their original coordinates. The innerMinor function computes the permanent of the resulting matrix exactly.

Scan indices in increasing order. Store two R-bit masks for the most recent pending (unmatched) rows and columns; bit d−1 at site t represents site t−d. Two totals u,l count older pending row/column endpoints. In that block the coefficient of X^i Y^j counts partial choices with i,j older endpoints that have yet to mark a unit gap. An older endpoint may close only after marking exactly once.

At each site separately open its retained row and column, or close them to opposite endpoints present before this site. Matching a specific recent endpoint of age d costs wd. Matching an older endpoint has u−i or l−j choices among already marked endpoints. Each still-pending endpoint of age R matures with generating factor X+R (for a row) or Y+R (column): it remains unmarked or chooses one of the R past unit gaps. Next translate the polynomials by (X,Y)→(X+1,Y+1) for the current unit gap. Each previously unmarked mature endpoint can choose it exactly once. At closure a longer edge therefore has exactly d choices and a short edge pays exactly wd. Closing only preexisting endpoints forbids a diagonal match. Missing rows/columns have a single null decision. Take the coefficient of the fully cleared state to count all perfect matchings; pruning outstanding endpoints exceeding the number of future possible partners is exact.

For each of the at most 4^R mask pairs, the difference u−l is determined by the processed surplus of rows over columns and the mask populations. Hence there are O(n) pairs u,l per mask pair, each storing O(n²) integer coefficients. Each site uses ≤(R+2)² endpoint-choice pairs per block; each bivariate Pascal translation costs O(n³) integer operations per block. This gives O(4^R(R+2)² n^5) arithmetic operations and O(4^R n³) integer slots. The new recurrence uses BigInt for all weights and matrix coefficients. The independent sweep is finite and does not extend the eventual theorem to all orders.

Source filenames and blob IDs in tharunekam/math-work:
- distance-minor.js 9cae57fc533c8e86fa76f50cbc06b15461b3824b
- inner-minor.js 89261476e17a227c809d4115ff0fb6d90cb90609
- check-inner.js e3eca283b97792f2601d9ad640f7d703db3f7dd2
- scan-inner.js 9b31f4b04a0d92674d5473269358c44e4e4ab649

Run node check-inner.js. Full receipt: {"exhaustive":5059,"random":175,"whole":28,"largestWholeDirect":17,"naturalCrosscheck":[18,22]}. The exhaustive checks cover all equal-cardinality deletion pairs for the profiles tested at n≤6, including zero and nonmonotone weights. Random tests include holes and arbitrary short weights. The 28 full tests at n=4,…,17 use independent exact subset DP on [2,1] and [3,1,2]. The natural reference crosscheck uses the distinct natural-distance marked-edge DP.

Run node scan-inner.js n K for each listed dimension. For K=2 all 43 nonidentity placements over n=3,…,45 strictly exceed the natural permanent; for K=3 all 135 placements over n=4,…,30 do; for K=4 all 437 placements over n=5,…,23 do. Total 615 exact positive comparisons. Raw per-dimension outputs are in the separate transcript. The algebraic complexity result applies to any fixed R and all n. A conventional finite rook expansion on an additional changed outer corner block composes with this oracle by repeated calls with deleted rows and columns.

Full per-dimension JSONL transcript, scan-inner.jsonl: 41213ad91642854e65ec848828663ad447ccd643.
