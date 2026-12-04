# An integral q3443 hole mask with a fractional tiling

The fourteen holes in `fractional.json` have quadrant counts (3,4,4,3), no holes on the center row or column, and hit all 60 local masks in each reflected corner. The file constructs a nonnegative rational tiling of all 1,075 remaining cells by 215 units of V-pentomino placements. It is an exact certificate for a relaxation of packing. The tile variables may be fractional.

Each record [r,c,a,b,m] assigns weight m/D to both the V with horizontal arm on row r+a and vertical arm on column c+b in the 3×3 box anchored at (r,c), and its half-turn mate (30−r,30−c,2−a,2−b). The coordinates are 0-based. The single common denominator and all numerators are decimal strings in the certificate. There are 493 half-turn orbits. Every covered cell has total numerator exactly D and every hole has total zero. The verifier adds positive integers and checks all 1,089 totals exactly.

This implies a scope limitation for compact proofs. Give every board cell an arbitrary real weight and consider any per-tile linear bound. By summing the per-tile bounds with these nonnegative rational multipliers, every such inequality about covered cell values and the tile count remains valid for this integral hole mask. Equivalently, its complement's indicator is in the nonnegative rational cone of legal placement indicators, with total coefficient 215. Thus even using arbitrary families of single-placement linear weights, requiring integral holes, and keeping all 240 corner hits cannot exclude the q3443 class.

## One joint-placement inequality

Any three pairwise-overlapping placements have at most one member in an actual packing. In the certificate, the placements (5,9,2,2), (7,10,2,0), and (7,11,0,0) overlap pairwise and have no common cell. The sum of their three numerators is 6452693808673720792592742138229966843456, greater than D=4932788298269483537683340421464696409928. This inequality excludes this particular fractional covering. The verifier finds 172 violated conflict triangles in its positive support. These facts alone do not say whether other fractional coverings of the same hole mask satisfy all conflict-clique bounds.

## Reproduction

Use the two frozen mask files identified in `FINITE-BOARD.md` and run `python -I verify-fractional.py fractional.json local-hole-cuts.json nw-masks.json`. The verifier uses the Python standard library. The candidate support was found by an LP with a half-turn symmetry restriction. Sparse rational elimination recomputed its coefficients, and the verifier checks the resulting certificate independently. There is no dependency on either the LP solver or rational elimination to check validity.
