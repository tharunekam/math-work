# Cubic minimax at rank 24 after the fixed optimal fifteen entries

The sharp rational price is 2363/1728. A witness appends 4331, 5664, 7637, 8546, 10738, 12107, 13970, 16316, 18904. It has 2,600 distinct unordered triple sums, and its tight deadline is the last rank.

The triple-mask branch-and-bound in `node optimize_from_optimal15.mjs 24` used 691,637 recursive visits at this rank. It computes candidate masks by shifting the stored triple mask twice along old elements, and applies each candidate's two-copy collision test separately. The fixed-threshold pair-difference verifier in `node verify_optimal15_pair_frontiers.mjs` independently exhausted the strict level sizes 1,695,17730,105881,204221,165092,51197,5819,166,0. The files do not require external packages. These are finite computer lower and upper bounds for the prescribed fifteen entries. See Optimal15Rooted21To23.md for the proof of the pair-difference criterion.
