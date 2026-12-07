# Mixed terminal descent through 76 signed matrices

For every n≥4, if the last sphere of the original signed four-mark Cayley graph has at most 76 points and contains a matrix whose negative is outside it, then its predecessor has at least as many points. The previous bound is 74. The complete spectra through n=1340 and the large-level parity of terminal size reduce the proof to a terminal of exactly 76 at n≥1341. Assume that its predecessor has fewer than 76 points. It is enough to produce 152 distinct signed positions in the last two spheres.

By opposite-terminal-splits-through-50.md the opposite split groups have projective right distance at least 51 under this assumption. By rotated-split-distance-34.md every split is at right distance at least 34 from the left rotation of any split. A two-step center chain joining opposite split groups pays at least 2(4+ceil(3·51/2))−8=154 signed positions. The shortest chain between the split sets has paired interior; the eight allows every possible loss at the two ends. Otherwise the cusps lie in distinct reflected components. A folded pure component pays at least 150 signed neighbors by the length-50 principal systole. Any separate cusp supplies at least four additional positions. A folded cusp and its mirror each have at least 75 projected closed neighbors. Each contains a paired site (two or fewer split centers cannot form a folded cycle), giving a second lift at all four positions of its star. Together they pay at least 158. Hence all remaining charts lift faithfully and the two cusps are disjoint.

As in the proofs through 68 and 74, write s=2 or 4 for the number of splits and j for the number of paired sites in each cusp. For a center at distance d from its nearest split, a shortest two-step chain costs at least 5+3d signed right positions in its cusp. Left images of all splits escape individually invariant pure neighborhoods: otherwise their reflected mates force two pure centers at distance ≥51−2=49, whose signed right cost exceeds 152. Such images also escape both cusp neighborhoods by the 34-step left-rotation separation and the two reflected cusp costs. The isolated one-split right additions are disjoint from these external left marks.

| Splits | Partitions | Below 152 initially | Below after parity | Residual after fixed and isolated additions |
|---:|---:|---:|---:|---:|
| 2 | 66,261 | 109 | 85 | 11 |
| 4 | 54,509 | 115 | 80 | 13 |

With s=2, ten residuals have a single pure component. Their (j,pure size) pairs are (5,27),(6,25),(8,21),(9,19),(10,17),(13,11),(14,9),(16,5),(17,3),(18,1). The largest deficit is eight. Rotate each split together with a paired site within two of it. Any return to a cusp neighborhood forces a center at distance ≥31 from its split and exceeds the total cost. A return to the fixed pure component forces two pure centers at distance ≥51−4−2=45. Their chain costs at least 144 signed points, and the two disjoint paired stars cost another sixteen. All eight marked lifts are external. The last residual has j=8 and pure sizes 9+6+6, with deficit two. Extremal neighborhoods have sizes 18,12,12; an excess neighbor pays the deficit. Only the two sixes can exchange. Each cusp costs at most 33 and has radius at most nine. The left rotations cannot return to either cusp, nor hit a fixed target: twice the cusp radius plus any target's closed diameter is less than 51. Absence of an external left rotation would place all nine sources in one extremal hexagon neighborhood. The one-split transfer has 1,320 markings and none fits the signed budget.

For four splits at j=0, the pure patterns are 18+18 and 24+6+6; each lacks four signed positions. The four separate right S-neighbors of the splits have two lifts where the reference right count had only one, as in the earlier adjacent-split argument. At j=18 with no pure component the deficit is twelve. Choose both splits and a paired site within two of the adjacent pair on each side. Their rotations miss both cusp right neighborhoods: each cusp costs at most 75 and has center radius ≤23, with 2+1+23<34. The six projected marks give twelve signed lifts.

For the other ten four-split residuals, the deficit is four except for j=5 where it is two. An exchanged pure pair gains at least four signed positions if either closed neighborhood grows by one. If all pure components are individually fixed, the split rotations already suffice. In the patterns 8+6+6 and 6+6+6 the third component is fixed. The reflected centered inventories for six and eight sites have no exposed neighborhood at 13 or 17 respectively; any growth there also pays at least four. We may assume extremality throughout.

| j | Pure sizes | Cusp cost cap | Maximum center distance to nearest split |
|---:|---|---:|---:|
| 5 | 13+13 | 25 | 6 |
| 8 | 8+6+6 or 10+10 | 35 | 10 |
| 9 | 6+6+6 or 9+9 | 39 | 11 |
| 10 | 8+8 | 43 | 12 |
| 12 | 6+6 | 51 | 15 |
| 13 | 5+5 | 53 | 16 |
| 16 | 2+2 | 63 | 19 |
| 17 | 1+1 | 67 | 20 |

For j≤13, twice the cusp radius plus one is at most 33, so all cusp rotations avoid both cusps. Twice that radius plus any possible pure closed diameter (at most twice its size) is below 51, so a single pure neighborhood cannot receive sites from opposite cusps. By reflection an invariant target cannot receive any such site. Consequently every site of one cusp must land in a single member of an exchanged pair unless an image escapes. An escape and its reflected mate now add four signed positions. When j=12 or 13 the j+2 sources exceed the target capacities 12 and 11. At j=16 choose seven sources within ten of the two adjacent splits by a rooted two-step traversal. Their number exceeds the two-site capacity six, and 10+1+19<34. At j=17 choose five sources within six, exceeding the singleton capacity four, with 6+1+20<34. The opposite-distance test for these restricted sources is stronger still.

For the remaining six rows place the two adjacent splits and the j paired sources into one extremal target. The signed score counts both right neighborhoods, both rotational lifts and the predecessor translation, as in mixed-terminal-seventy-two.md. The precomputed-star verifier agrees with the earlier matrix-by-matrix routine on tests including affordable and exposed markings.

| Pure size | Closed size | j | Cap | Markings | Pass distance exclusions | Within cap |
|---:|---:|---:|---:|---:|---:|---:|
| 13 | 25 | 5 | 25 | 5,114,648 | 1,967,470 | 0 |
| 6 | 12 | 8 | 35 | 810 | 54 | 0 |
| 10 | 20 | 8 | 35 | 14,090,076 | 2,614,445 | 0 |
| 6 | 12 | 9 | 39 | 180 | 6 | 0 |
| 9 | 18 | 9 | 39 | 594,880 | 74,308 | 0 |
| 8 | 16 | 10 | 43 | 48,048 | 3,828 | 0 |

This exhausts the 24 residual partitions. Run `node verify-mixed-terminal-76.cjs` for the height-three partition calculation, the fixed-component inventories and the one- and two-split transfer checks.
