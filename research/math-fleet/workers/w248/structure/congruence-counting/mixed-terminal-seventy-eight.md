# Mixed terminal descent through 78 signed matrices

For every n≥4, a signed terminal sphere of at most 78 matrices containing a matrix whose negative is outside that sphere has at least as many matrices in its preceding sphere. Through 76 this is the previous mixed theorem. The large-level terminal population is even; the complete small levels reduce the new case to n≥1341 and exactly 78 signed terminal matrices. Assume the preceding sphere has fewer than 78. It suffices to account for 156 signed positions in the last two spheres.

Under that assumption opposite terminal splits are at projective right distance at least 51, since any shorter distance forces at least 348 signed predecessors. Every split is at distance at least 34 from the left rotation of every split. A shortest two-step center chain between opposite split sets has paired interior. The projective right count is at least 4+ceil(3·51/2)=81. At each of its two split endpoints at most three signs can be lost: its right rotation always has both signs. Thus this chain alone pays at least 156. Otherwise the split groups lie in disjoint reflected cusps. A folded pure component pays at least 150, and each of the two separate cusps supplies at least four. A folded cusp and its reflected mate each have at least 75 projected right positions plus a second sign at all four positions of a paired center's star, giving at least 158 altogether. It remains to consider faithfully lifted components.

Use the signed height-three table, the odd fixed-component parity bound, and the fixed and isolated additions as in the proof through 76. If the left rotation of a split reached a fixed pure neighborhood, its reflected mate would give two pure centers at distance at least 49. Their right chain pays at least 156. A return to a cusp is excluded by its radius cost 5+3d and the 34-step separation. Here j is the number of paired sites in each cusp and s the total number of splits.

| s | Partitions | Initially below 156 | Below after fixed parity | Residuals |
|---:|---:|---:|---:|---:|
| 2 | 80,524 | 149 | 117 | 33 |
| 4 | 66,261 | 146 | 94 | 2 |

## The single-split cusps

For j=0 the sole pure component has 38 sites. Its baseline closed size 69 must increase by at least one: the complete reflection-centered census through 69 has 184 connected swapped charts at size 68 and 104 connected fixed charts at 69, none with an exposed witness at every site. This supplies the last two signs beyond the isolated-split and fixed-component additions.

Fourteen positive-j residuals have individually fixed pure components, including the distinct pair 16+6 at j=8. Except for the j=16 singleton pure size six, each deficit is at most eight. Rotate the split and a paired source within two on each side. A return to a cusp requires a center at least 31 from its nearest split. A hit in any invariant pure neighborhood forces pure centers at least 51−4−2=45 apart; they pay at least 144 and the two separate paired cusp stars add sixteen. Thus all eight signed left images are available. For j=16 the six-site pure closed diameter is at most twelve. Choose three sources within four on each side. Each cusp radius is at most twenty, so these rotations cannot return to the cusps; opposite images are at least 43 apart and cannot hit the same fixed pure neighborhood. The twelve signed images suffice. The empty pure partition at j=19 similarly has cusp radius at most 24; three sources within four on each side escape by 4+1+24<34.

The other seventeen rows have repeated pure sizes. Individually fixed targets release the close split and paired rotations as above. For an exchanged pair, every extra right position on each member gains four signed positions. Except in the 6+6 row at j=13, where the deficit is six, one may assume all pure neighborhoods extremal; any increase in a fixed third component gains two, which pays the deficit in all such rows. For j≤14 every full cusp source used has distance at most sixteen from its split, so all its left rotations miss either cusp neighborhood. In every case twice that radius plus the actual target's closed diameter is below 51; the generic bound of twice its pure size suffices in these rows. Consequently an invariant target cannot receive such images and a single member of the exchanged pair must receive all selected images unless an escaping rotation and its reflected mate pay four signs.

| j | Pure patterns needing a transfer or capacity check | Maximum signed cost per cusp |
|---:|---|---:|
| 5 | 14+14 or 16+6+6 | 23 |
| 6 | 13+13 or 14+6+6 | 27 or 26 |
| 8 | 8+8+6, 10+6+6, or 11+11 | 33 |
| 9 | 8+6+6 or 10+10 | 37 |
| 10 | 6+6+6 or 9+9 | 41 |
| 11 | 8+8 | 45 |
| 13 | 6+6 | 53 |
| 14 | 5+5 | 55 |
| 16 | 3+3 | 61 |
| 17 | 2+2 | 65 |
| 18 | 1+1 | 69 |

At j=13 there are fourteen sources. If the target has 12 positions, two images per side escape and pay eight signs. If it has 13, its increase has already paid four, while another image escapes. At j=14 fifteen sources cannot fit into eleven positions. At j=17 take seven within twelve of the split, with total cusp radius at most twenty. At j=18 take five within eight with cusp radius at most 21. The respective capacities are six and four; the selected radii keep the rotations clear of both cusps. For j=16 choose eight sources within fourteen, including the split, while the whole cusp radius is at most eighteen. These rotations miss both cusps by 14+1+18<34. The two extremal three-site targets each have closed size eight. Of the six possible full placements obeying the backward-ray exclusions, none has three-step exposure for all seven selected paired sites, even without any score cap. Exposure of the whole paired set implies exposure of every subset.

For every other extremal transfer use the complete integral one-split marking test. This includes 39,893,548 placements on the fourteen-site targets, 108,203,633 on the eleven-site targets, and 16,882,948 on the ten-site targets at j=9. The ledger lists each actual shape and all intermediate counts. The only affordable exposed markings in the entire census are sixty in the j=6, 13+13 row.

## The sixty remaining markings

Both exchanged pure neighborhoods have size 25; each independently has diameter eleven. Every affordable exposed cusp has signed right score 27, so the two pure and two cusp contributions already pay 154. Normalize its split to the identity in a right chart. The original split is U=T^(±k), which commutes with T. The normalized coordinates of actual left translations of a paired cusp source UX are therefore T X and T⁻¹X. From all paired stars the right count contains both signs, and the extra two-sign positions at the split are its right rotation and the predecessor translation Y in the one-split score.

For each of the sixty markings the verifier finds a paired source and a signed left translation whose projected image is within two of the split, at a location where the signed right score did not yet count both lifts. No chart collision can identify two distinct sites in this local test at n≥1341. No opposite cusp reaches that site by the 51-step separation. Each pure target contains the rotation of a split, so every point of that target is at least 34−11=23 from either split. Thus one genuinely additional signed position is available in this cusp and another in its reflected mate, reaching 156. The sixty source indices, signs, and resulting matrices are stored individually.

## The double-split cusps

Only j=0 with pure sizes 25+6+6 and j=8 with 9+6+6 remain; each lacks four signed positions. At j=0 both right S-neighbor signs of each of the four splits supply the known four additions. At j=8 the fixed nine-site neighborhood is even, so an increase from its minimum of eighteen pays at least four signed points; the exchanged sixes also grow together. At the extremal sizes the cusp costs at most 35 and has radius at most ten. The opposite-distance and left-rotation bounds force the entire cusp into one of the exchanged twelve-point hexagon neighborhoods. The double-split transfer has 810 markings, 54 passing the distance checks, and minimum signed cost 40, greater than 35. These cases close the mixed signed comparison.

Run `node verify-mixed-terminal-78.cjs` for all partitions, the fixed 38-site check, every extremal transfer and the explicit sixty left-translation witnesses.
