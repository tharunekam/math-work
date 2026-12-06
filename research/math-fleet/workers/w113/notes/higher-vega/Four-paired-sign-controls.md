# Four sharp simultaneous controls for the original paired half transfer

Use the involution, original signed edge indicator B, and unordered energy E from Involution-half-transfer.md. Four equally likely masks 7, 71, 72 and 88 improve the six-choice bound on every normalized original weighting. They give

    m(w) ≤ [E(w) − Σ_{i∈L} t_i² − Σ_{B_ij≠0} t_i t_j − t₀t₁ − t₀t₂ − t₁t₃ − t₅t₇]/4.

On the four edges represented by the extra terms the four orientations all satisfy the sign constraint. On every one of the remaining ten signed edges exactly three of the four orientations satisfy it. This gives the bound immediately upon averaging the original physical costs. Any first-order absolute gradient gains in the two complementary selectors still apply.

The vectors of coefficients are jointly sharp for this averaging question. Every edge among the ten occurs on a frustrated four-cycle (i,4,j,6) with i in {0,1,2} and j in {5,7}. Each orientation frustrates at least one edge of each such cycle. If a distribution frustrates each signed edge with probability at most 1/4, the four probabilities on any such cycle must all be exactly 1/4. The four remaining probabilities each attain zero in the displayed construction.

For the regular pairing t=(1,3,3,3,7,6,7,1)/62 the displayed bracket gives E numerator 651, internal-square numerator 109, signed-edge numerator 217, and extra numerator 21, each over 62². The resulting unordered upper bound is 19/961. On arbitrary weights the sharpened sign-free expression and the twelve-policy minimum provide computable sufficient regions.

For an exact illustration of the scope, take the integer capacities (4,1,5,1,4,5,1,8,4,2,2,1,5,6,2,1)/52. The independent mass is 20/52. The least unordered cost among the 256 unrounded paired selector endpoints is 355/(4·52²), while the original graph has a half of cost 31/52² on the whole-vertex mask 37827. Pair totals are free in the seven-dimensional exact reduction, which includes this witness.
