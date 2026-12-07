# Transfer in terms of center rises

Write R_z for the number of 0-to-1 changes during the n updates starting at a, and count black sites B_z on the n rows starting at a. Every physical Rule 30 orbit satisfies

    B_(z+2) − B_z ≤ 5R_z + 6,
    B_z − B_(z+2) ≤ 5R_z + 7.

The checker tests two integer potentials on the 128 states consisting of the current center and its six eastern neighbors. In every transition it permits either next center color and either far-eastern bit. It verifies 1,024 inequalities, which telescope on any true orbit. On each monochromatic center run the signed discrepancy counts bit disagreements. A final boundary rise adds at most five to its allowance. Summing over runs therefore bounds total disagreements by a constant times the number of runs. Each disagreement affects at most two temporal flips, so a sublinear center flip count propagates east, with equal empirical black fractions at every fixed even distance. The western flip estimates in math-work PR #416 propagate the sublinear count west; the two-site comparison gives equality of fractions there as well. These implications allow an interior limiting fraction. At the two-step level the inequalities additionally quantify the discrepancy on every finite window.

The coefficient 5 in the second inequality is best possible even with unrestricted fixed additive error. On the previously verified 155-site, temporal-period-10 torus at the proper phase, the center is white once in ten rows, the eastern site is white six times, and the center has exactly one rise. Thus B_z−B_(z+2)=5 per period. The corresponding positive-side coefficient has the displayed upper bound. The 53/9 direct population inequality can be stronger when center black ticks are isolated; the signed comparison accounts for long runs.

Both additive constants are optimal for arbitrary coefficients on R_z. A permanently white boundary with initial eastern word 58 gains six black observations at z+2 in ten rows; a permanently black boundary with initial word 37 loses seven in nine rows. Both have R_z=0, and Condrey’s constant-trace completion realizes each right half on a true orbit.
