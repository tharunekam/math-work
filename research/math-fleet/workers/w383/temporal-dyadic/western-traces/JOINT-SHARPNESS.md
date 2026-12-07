# Simultaneous sharpness at western distances one, three, and six

For any three nonnegative weights u,v,w, the best possible leading coefficient in a uniform bound for u F_(z−1)+v F_(z−3)+w F_(z−6) by a multiple of F_z plus an endpoint error is exactly 2u+3v+5w. With this leading coefficient the smallest possible endpoint error is 2u+4v+8w. The three upper bounds add, and the following common witnesses attain both optimizations.

* The space-155, time-10 torus from SHARP-FLIP-TRANSFER.md gives two central flips and 4, 6, 10 at the three western sites every period.
* In the actual singleton interval [54703,54711) the counts are 0 and 2, 4, 8. The separate finite seed {−13,−7,7} gives the same four counts on its first eight updates.

For the static spatial 11 counts D_i on those rows, the same leading coefficient 2u+3v+5w is optimal. The sharp endpoint constant becomes u+3v+6w. At distance one the local potential for D_(z−1) ≤ 2D_z+1 takes the eight values 0,0,1,1,1,0,1,1 on the register z−1,z,z+1 (indices increasing from the least significant bit). The distance-three and -six potentials are in PAIR-COUNTS.md. A whole period of the same torus gives the counts 1; 2, 3, 5 by equality of rises and falls. Over the first 13 rows of the finite seed {−19,−18,−14,−13,−10,−8,−7,−6,6,9,10,12}, the counts of spatial 11 are 0; 1, 3, 6. This latter seed was located by a finite SAT model and then checked by direct independent Rule 30 evolution. No claim of equality on the actual singleton is made for the combined static-pair endpoint constant.

Hence no nonnegative linear combination of these three activity tests improves the stated leading constants or endpoint terms for general orbits. The conservation identity for temporal flips and spatial black pairs holds on every interval. Proving the single-seed half-density still requires a separate asymptotic argument.
