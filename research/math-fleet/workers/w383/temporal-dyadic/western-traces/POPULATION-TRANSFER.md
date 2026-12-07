# Sharp temporal population bounds two sites west

For any Rule 30 orbit on the integers, let B_z and W_z count the black and white rows at site z in [a,a+n). Let R_z count the white-to-black changes during the n updates starting at a. Four finite inequalities hold on the same observation interval:

    B_(z−2) ≤ 4 B_z + 3,           W_(z−2) ≤ 2 W_z + 2,
    B_(z−2) ≤ B_z + 3 R_z + 2,     B_z ≤ B_(z−2) + R_z + 2.

Every displayed coefficient and endpoint error is sharp for general Rule 30 orbits. For the first two bounds this means that even allowing arbitrary finite endpoint error does not permit a smaller multiplicative constant, and that the displayed endpoint error remains necessary even at a larger finite multiplicative constant. For the latter two statements the coefficient of the unweighted black count is held at one.

The proof records the three cells at z−1,z,z+1. For each proposed inequality the one-step excess is at most the increment of the associated integer potential in `population-certificate.json`. All 32 neighborhoods covering the five sites z−2 through z+2 are verified. Summing over time leaves an endpoint difference bounded by the range of the potential.

Two genuine periodic configurations determine the leading factors. A space-25, time-5 torus gives (B_z,B_(z−2),R_z)=(1,4,1). A space-12, time-3 torus gives (2,1,1), hence (W_z,W_(z−2))=(1,2). Repeating their periods rules out every smaller leading factor. The checker verifies the local Rule 30 update, including both periodic boundaries, for each cell and each time.

The endpoint terms are attained on the actual distinguished singleton. On [76,79) the center is white on all three rows and the site two west is black on all three. On [0,2) the center is black on both rows and the site two west is white on both. On [42,46) the black counts at z=0 and z−2 are one and three, with zero central rises. These three intervals establish all four endpoint claims, including sharpness of the time-zero endpoint with zero central rises.

Consequently every subsequential pair of empirical black frequencies (p,c), where p is central and c is two west, obeys c/4 ≤ p ≤ (1+c)/2. For the singleton this is a quantitative transfer of color population independent of flip-density measurements. It leaves the value and existence of the central natural density open. The standalone finite checker is separate from the native Lean receipts.

## Earlier same-parity inequalities

The two raw population inequalities in this note were already independently kernel-verified in the worker’s `weighted/TwoStepBlack.lean` and `weighted/TwoStepReverse.lean`. The direct results specific to the present module are the two signed population constraints involving the number of center rises. The older `weighted/TwoStepSharp.lean` also proves the reverse white coefficient and offset optimal.
