# Literal signed split-star controls at every level from 4 to 160

A breadth-first search with four distinct signed generators checked every one of the 137,708,856 actual matrices across these 157 levels. It uses the first primitive row and a Bezout phase to index each full signed matrix separately. It always traverses the original signed graph and reads the antipodal distances independently.

At levels 70, 81, 82, 87, 89, 101 and 159, the scan finds eight positive split exponents in the open range 0<2(k+1)<n. Every two-layer split has exactly six signed positions in its closed projective star within the last two spheres; every one-layer split has exactly seven. Level 101 has adjacent splits at 29 and 30. At level 159 the split exponent 34 has positive and negative distances 34 and 35; both signs of the outward translation have distance 35, so that site really is a paired terminal required by the complete cusp profile.

The controls record each four-site star, the genuine signed order and the signed diameter. The full-word proof at all eligible levels is in `signed-split-star-heights.md`. Run `node literal-signed-split-star-controls.cjs $(seq 4 160)` to regenerate the rows.
