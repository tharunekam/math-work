# Mixed signed terminal descent through population 74

For every modulus n≥4, if a terminal sphere of the original four-mark group SL₂(ℤ/n) has at most 74 elements and contains a matrix whose negative lies outside that sphere, its preceding sphere has at least as many elements. Through population 72 this follows from mixed-terminal-seventy-two.md. The exact ranks handle n≤1340. Larger terminal populations are even, so the new mixed case has exactly 74 signed elements. It suffices to exhibit 148 signed positions in the union of the last two spheres.

The opposite-split certificate through radius 48 gives opposite distance at least 49 for this argument. Its sole possible exception has n=1511, absolute exponent 49 and signed diameter 51. The verified translation circle then contains 822 signed elements at distance 50, already settling that case. The rotated-split certificate through radius 31 gives distance at least 32 between any split and the left rotation of any split.

Use the two-step connected components, right closed neighborhoods, signed lifts, three-step exposure and rooted height-three table of the proofs through 68, 70 and 72. A folded pure component pays at least 150 signed positions and a folded cusp component with its disjoint mirror pays at least 150 altogether. For a component meeting both opposite split groups, take a shortest chain between the groups. Its interior is paired. The chain has at least 4+ceil(3·49/2) projected right positions and loses at most eight signed lifts at its ends (at most four per end, even before additional right marks). Thus it pays at least 148. We may assume faithful integral charts and two disjoint reflected cusp components.

Write s=2 or 4 for the number of splits and j for the number of paired sites in each cusp. The distinct pure sizes, odd-component parity, isolated-split right gains and individually fixed pure-component left gains are treated as in the through-68 argument. In particular, the left rotation of a split cannot reach a cusp right neighborhood: the receiving center would be at distance at least 31 from its split set, and its signed right cost and that of its mirror already exceed 148 by the bound 5+3d. If it reaches an invariant pure right neighborhood then the corresponding two pure centers have distance at least 47 and cost at least 150 there. These additions give the following complete partition counts.

| s | Partitions | Initially below 148 | Below after parity | Residual after fixed and isolated additions |
|---:|---:|---:|---:|---:|
| 2 | 54,509 | 93 | 75 | 21 |
| 4 | 44,624 | 90 | 54 | 0 |

Ten residuals have just one pure component. The pairs (j,pure size) are (5,26), (6,24), (8,20), (9,18), (10,16), (13,10), (14,8), (15,6), (16,4), (17,2). The deficit is six except for (6,24), where it is eight. Rotate each split and one paired source within two of it, available by connectedness. Each of these four projected marks supplies two signed positions. A return to a cusp right neighborhood forces a cusp center at least 32−2−1=29 from its split, exceeding the combined cusp budget. A return to the fixed pure neighborhood forces two pure centers to be at least 49−4−2=43 apart. That pure component needs at least 2(4+ceil(3·43/2))=138 signed right positions, and the disjoint paired stars in the cusps add sixteen. All eight signed left positions are therefore external. A further residual has j=18 and no pure component, with deficit ten. If 148 positions have not been paid already, each cusp costs at most 73 and has center radius at most 22. Take three sites within four of its split along a rooted two-step traversal. Their six projected left rotations over both cusps are external since 4+1+22<32, contributing twelve signed positions.

Each of the other ten residuals lacks only two signed positions. Any additional projected pure right neighbor pays this deficit. Assume therefore all pure right neighborhoods extremal. Their per-cusp signed right budgets and distance bounds are as follows. For a center at distance d from the single split, a shortest two-step chain costs at least 2(4+ceil(3d/2))−3≥5+3d. Only three missing lifts can occur in the split star, at the split or either translation neighbor.

| j | Extremal pure sizes | Cusp cost cap | Radius |
|---:|---|---:|---:|
| 5 | 13+13 | 23 | 6 |
| 8 | 8+6+6 or 10+10 | 33 | 9 |
| 9 | 6+6+6 or 9+9 | 37 | 10 |
| 10 | 8+8 | 41 | 12 |
| 12 | 6+6 | 49 | 14 |
| 13 | 5+5 | 51 | 15 |
| 16 | 2+2 | 61 | 18 |
| 17 | 1+1 | 65 | 20 |

Through j=13 every left rotation of a cusp source misses both cusp neighborhoods since 2R+1<32. For a q-site pure target its closed diameter is at most 2q by two-step connectedness. Each possible target satisfies 2R+2q<49. Thus it cannot receive images from both opposing cusps. Reflection precludes images in a fixed target, and forces all images from a given cusp into one member of the exchanged pair unless one escapes. An escaping position gives both signed lifts. In the 8+6+6 pattern only the two sixes can exchange. For j=12 and 13 the extremal capacities 12 and 11 respectively are below j+1. For j=16 take seven sites within twelve of the split, more than the six places in the two-site extremal neighborhood. For j=17 take five within eight, more than the four places in the singleton neighborhood. In these last two cases the selected rotations still miss both cusp neighborhoods, by 12+1+18<32 and 8+1+20<32, and twice the selected radius plus the target diameter is less than 49.

The remaining six transfer tests place a marked split and j distinct paired sources into a single extremal projected target. The closed right score counts both signed neighborhoods and the missing signs at uS and the predecessor translation as in mixed-terminal-seventy.md. Every selected paired source must have an exposed three-step witness. The integral exclusions persist under reduction. The checker enumerates all extremal charts at each stated closed cost.

| q | Closed size | j | Cap | Markings | Affordable | Exposed and affordable |
|---:|---:|---:|---:|---:|---:|---:|
| 13 | 25 | 5 | 23 | 6,483,047 | 0 | 0 |
| 10 | 20 | 8 | 33 | 15,389,644 | 100 | 0 |
| 6 | 12 | 8 | 33 | 1,320 | 0 | 0 |
| 6 | 12 | 9 | 37 | 396 | 0 | 0 |
| 9 | 18 | 9 | 37 | 666,518 | 156 | 0 |
| 8 | 16 | 10 | 41 | 57,816 | 500 | 0 |

Run `node verify-mixed-terminal-74.cjs` to reproduce the partition table and the marked transfers. This settles the mixed last-sphere comparison at population 74. Fully paired terminals and comparisons earlier in the sphere sequence require their own arguments.
