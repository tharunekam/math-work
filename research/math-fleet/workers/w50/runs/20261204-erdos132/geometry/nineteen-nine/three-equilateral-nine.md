# A moving nine-point seven-distance family

The distance word `001210234042052240205012300520302666` occurs in the generic two-observer output of seven-core chart 2141. Its saturated cubic dimensions are seven and nine.

The simultaneous pin permutation (0 3 5)(4 2 1)(8 7 6) preserves every distance. The first orbit is an equilateral triangle, so the permutation is a rotation through 120 degrees after a possible reflection of the whole plane. All three orbits share its center.

Normalize the circumradius of the first triangle to one. Let ω be the cube root of unity with positive imaginary part. The triangle at (0,3,5) is (1,ω,ω²). The orbit at (4,2,1) has two equal cross-distances to each vertex of the first. It must be axially aligned, and therefore is (−t,−tω,−tω²) for a real nonzero signed t. The distance between sites 0 and 4 has square (1+t)², so t≠−1.

Site 7 has that same squared distance from both sites 0 and 4. Its two possible coordinates are ((1−t)/2, ±√3(1+t)/2). Rotation determines sites 8 and 6. In the positive-sign branch the squared distance of site 8 from site 4 differs from the required 1−t+t² by 3t(1+t), which forces a degenerate value t=0 or t=−1. The negative-sign branch gives the complete family.

Scale by two and express coordinates (x,y) using the norm x²+3y².

| Site | x | y |
| --- | --- | --- |
| 0 | 2 | 0 |
| 1 | t | t |
| 2 | t | −t |
| 3 | −1 | 1 |
| 4 | −2t | 0 |
| 5 | −1 | −1 |
| 6 | 1+2t | 1 |
| 7 | 1−t | −1−t |
| 8 | −2−t | t |

The seven squared labels are, in order, 4(1−t+t²), 12, 4(1+t)², 4(4+2t+t²), 12t², 4(1+2t+4t²), and 12(1+t+t²). The integer checker `three-equilateral-nine.cjs` verifies all 36 pair identities exactly. The parameters representing the stated word have all seven values nonzero and pairwise different.

The extension computation uses `moving-nine-one-fresh.cjs`. The completed ten/seven theorem forces every additional site in a fourteen/eight board to see the shared eighth length on a spoke. The checker works in the full eight-variable palette and resolves every observer prefix by exact Gram equations. Each finite slice tests five compatible additional sites at the fixed eighth length. If such sites remain, the nineteen-site checker grades the original nine using its seven realized labels. Residual generic profiles require their own compatibility test. The eight first-spoke ranges are archived under `nine-seven-moving-eighth/` as they finish.
