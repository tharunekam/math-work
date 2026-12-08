# At most three true lengths per five-adic norm bank

At the first new grade above old diameter pairs in our stable F₂₅ problem, **each norm bank has at most three abundant true lengths, there are at most twelve in total, and every tile has at most seven doubles and 32 sites**. The lower bound is eight total true hues. The argument below uses integer second differences of physical squared lengths as well as the order of the spokes at each actual diameter.

## Three banks cannot all carry four hues

Initially t≤8 by EIGHT-DOUBLES.md. Fix any three banks and let G be their union on F₂₅ (degree 18, 225 unordered edges). Write T for the doubled digits, U for the missing digits, |T|=t, |U|=r, s=25+t−r. Starting with the full plane, doubling T adds 18t+e_G(T) edges. Removing U then loses 18r−e_G(U)+e_G(T,U). Consequently

    E_G−12s = −75+6t+e_G(T)−6r+e_G(U)−e_G(T,U).

If s≤25 the total-pair bound already gives E_G≤12s. Otherwise r≤7, so e_G(U)≤6r. For t≤7, 6t+e_G(T)≤63. For t=8, the eight digits have at least two edges of the omitted norm, by the independent seven-set intersection certificate in SEVENTEEN.md. Hence e_G(T)≤26 and 6t+e_G(T)≤74. No tile supplies a strict surplus for three banks of four hues. At least **two banks have ≤3 hues**.

## Exact mixed differences on eight doubled digits

Enlarge a chosen deficient bank to three ordered hues and the others to four as in EIGHT-DOUBLES.md. Fix an orientation for each old axis, with displacement δUᵢ of physical length D. Here δ is the common real scale, and the uᵢ=red(Uᵢ) have norm one. For two digits i,j write d=j−i. In their two-by-two table of **true squared lengths**, denote the four labels by a,b,c,e in the endpoint order 00,10,01,11. If r is the common first-variation residue array for this bank, the equations are

    r_b−r_a = −d·uᵢ,   r_c−r_a = d·uⱼ,   r_e−r_a = −d·uᵢ+d·uⱼ.

The residue array construction with possibly different additive cosets is in EIGHT-DOUBLES.md. In addition there is an **exact** second-difference equation in the physical field:

    (L_a−L_b−L_c+L_e)/(−2δ²) = Uᵢ·Uⱼ.

Here L is the vector of actual squared hues. The right side is integral and reduces to uᵢ·uⱼ; it is nonzero at this place for every pair of directions in μ₆. We never assume that a single L_i/δ² is integral. The checker therefore eliminates coefficient rows by exact **integer** operations, applying the same operations to the right sides modulo five. It rejects only an *identically zero integer row* having nonzero residue on its right. Even if a pivot vanishes modulo five this rejection is sound. We drop the first label column since every coefficient row has sum zero and subtracting its reference hue does not change any equation.

A quadruple with both columns constant, or both rows constant, forces two physically perpendicular diameter axes, impossible in the norm-one group. A quadruple with both opposite entries equal forces coincident physical midpoints. For the latter fact, the difference M of midpoints is perpendicular to both Uᵢ+Uⱼ and Uᵢ−Uⱼ, hence M=0 because the two disjoint diameter axes cross and are nonparallel. The digits of their midpoints differ. These three assignments are rejected before row elimination.

For each remaining bank, the very same four true labels on a given edge are used from *both* ends. At a pin, choose the upper endpoint of each neighboring diameter in either possible orientation. Each two neighbors must be strictly comparable, in opposite order for the upper right and lower left lists and in the same order for the upper left and lower right lists. This is the physical ordered-star theorem from FIFTEEN-HUES.md. Testing every choice of upper points at this pin permits all physical realizations, even when the choices at different pins are independent. The integer second-difference tests are made on the labels used by these shared edge assignments.

With a square designated deficient bank there are 52 eight-digit support orbits and 18 candidates after the preliminary first-order tests. The shared-edge and second-difference conditions eliminate all 18. With a nonsquare deficient bank there are eleven support orbits and fourteen preliminary candidates. Precisely one normalized digit-and-axis assignment survives the necessary tests, for deficient norm 2:

    T = (0,1,2,3,6,13,15,22),   u = (8,7,7,8,8,1,1,8).

This is an abstract candidate. There is no claim of a physical realization. If two banks are deficient and no square bank is deficient, both nonsquare banks 2 and 3 must be deficient. Multiplication of the digits by the real scalar 2 exchanges these norms, and the relative old directions stay unchanged when the normalizing real old scale is also multiplied by 2. The same exceptional normalized assignment would therefore have to represent both T and 2T with the given directions. Exactly four translations/rotations/conjugations send 2T to T as a set, and **zero** of them identify the eight unsigned axes. Thus no eight doubles are possible. Larger doubled sets already contain a forbidden eight-subset.

## A single four-hue bank is now impossible

Assume b_h=4 at one norm, with its six-regular digit graph H. There are 75 full-plane edges, and the old induced degrees within T are at most three by the saturated-star theorem. Starting with the full plane as above gives

    E_H−4s ≤ −25+2t+⌊3t/2⌋−2r+e_H(U).

The spectral polynomial in FOUR-HUES-PER-NORM.md shows the second eigenvalue is <13/4. Applied to the indicator of U this bounds e_H(U) by both C(r,2) and (11r²+325r)/200. Applied to physical weights it gives 200E_H≤11s²+325(s+2t). Finally 2d≤3t, 2d+m≤6t and 2l+m≤6u for the double/double, mixed, and singleton edges, u=s−2t. These give 2E_H≤21t+6u. For every 0≤t≤7 and t≤25−r≤25 with s>0, these bounds and E_H≤C(s,2)−t imply E_H≤4s. The 179 size cases are checked directly in twelve-hues.mjs. Four abundant hues would require a strict local surplus, a contradiction.

Run `node eight-double-second-differences.mjs` and `node twelve-hues.mjs`. These computations do not use a bound on the number of sites or a uniformizer of valuation one. The remaining eight- through twelve-hue grades and the alternative deepest singleton case remain open.
