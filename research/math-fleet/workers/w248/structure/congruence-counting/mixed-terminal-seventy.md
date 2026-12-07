# The original mixed terminal comparison through 70

For every n≥4 and every last signed sphere F containing an element without its central opposite, |F|≤70 implies g_(D−1)≥|F|. This extends the through-68 mixed theorem. The large-level terminal population is even by the pure-split parity argument. The exact original rank archive, complete from 2 through 1340, supplies the small moduli.

For n≥1341 a folded component has at least 75 projective right neighbors by the length-50 principal census. If folded purely paired it pays at least 150 signed positions; if folded in a split cluster, its reflected disjoint mate pays the same bound together with it. If the opposite cusp groups belong to one two-step-connected component, take a shortest chain between the two groups. They are at projective distance at least 46 by principal-and-cusp-through-50.md. Its interior centers are paired and at most six lifts are lost at its two split endpoints. The result is at least 2(4+ceil(3·46/2))−6=140 signed positions. We can assume the two reflected cusp clusters are disjoint and all components lift faithfully.

## Rotated cusp separation through 27

Any one of the two or four split sites is at right distance at least 28 from a left rotation of any split site. For a short integral word between these locations its lower-left entry, after normalizing sign, is c≡±1 modulo n. If c=1 the lower bound |a|+|d|−1 for its cost exceeds 27. Otherwise generate all 635,622 projective primitive bottom rows of integral marked length ≤27; the maximum coordinate magnitude is 2847 and also bounds a by inversion. This time c may exceed 2n−1. Enumerate every positive integer z and n≥1341 solving c=nz±1. Allow a≡±d or ±d±1 and enforce ad≡1 mod c. In the permitted exponent range this leaves 1,420 records or 332 distinct (n,k) in 150 moduli. For all 332 the verifier constructs and multiplies out a marked spelling of T^k of length strictly less than k. The signed split hypothesis excludes every one. This also covers opposite signs and the two consecutive absolute exponents when four splits exist.

## Component costs

For s=2 or 4 splits, let j be the number of paired sites in each cusp. Use the height-three signed lower table on the cusps and the remaining pure components. Odd multiplicity of an odd pure size forces one reflection-invariant component with an even right neighborhood, as in the through-68 proof. When all pure components are individually invariant, both signed left rotations from every split are external. The bound of 5+3d in a cusp, the separation 28, and the opposite distance 46 justify the same exclusion from other cusps and invariant pure components. For instance a paired site within two of a split has rotated images at mutual distance at least 42; a fixed pure component containing those images in its right neighborhood would contribute at least 2(4+ceil(3·40/2))=128 signed points. The two disjoint paired cusp stars contribute another 16. The analogous estimate for the split itself is stronger. Signed right additions at isolated splits are disjoint from these external left marks.

| Split count | Partitions | Initially deficient | Still deficient after the odd-center parity bound | Cases still needing work after the fixed and isolated additions |
|---:|---:|---:|---:|---:|
| 2 | 36,532 | 55 | 45 | 13 |
| 4 | 29,741 | 58 | 31 | 0 |

Seven residuals consist of a single pure component and a nonempty paired part of each cusp. Their (j,pure size) are (5,24),(6,22),(8,18),(9,16),(13,8),(14,6),(16,2). Each lacks six signed positions before left moves. The two splits and one paired source within two steps of each give eight distinct signed left positions outside every right neighborhood by the preceding bounds. For j=17 with no pure component the deficit is ten. The four close-source left rotations already give eight. At each split u, the two right locations uS and Y=T^{ε(D−1)} give an extra signed position whenever missed by the paired closed right neighborhood. Reflection gives two if either one is missed. If both locations were covered, two different paired source sites within distance two of u would be required. The only common closed neighbors when Y=u are u,uS, both unavailable as paired sites. When Y=uT^ε their only common right neighbor is u, since the graph has no triangles or squares. Rotating the split and both paired sites in each cusp now gives twelve signed positions.

The five remaining residuals have deficit two. If a pure right neighborhood exceeds its minimum, one additional projective point contributes two signed positions already. Individually fixed pure components cannot accommodate both reflected left images from close cusp sources. In the size patterns with two or three identical pure components, if any transfer is required there is one exchanged pair. In the three-component case the additional fixed hexagon cannot receive a reflected pair at the observed separation.

## A whole cusp in an extremal pure neighborhood

The pure-size patterns 6+6+6, 9+9, 8+8 and 6+6 correspond respectively to j=8,8,9,11. Their projective minimum closed sizes per pure component are 12,18,16,12. If the signed target 140 fails, the maximum signed right cost of each cusp is respectively 33,33,37,45, giving center radii at most 9,9,10,13 from its one split. The two-sided rotation separation is 28, strictly greater than 13+1+13. Thus no rotated cusp source reaches a cusp right neighborhood. The maximum pure closed diameters here are respectively 5,18,16,5. In each row twice its cusp radius plus that diameter is less than 46. No pure right neighborhood can accommodate left images from both cusp groups. If one projected left image escapes it contributes its two signed lifts. Failure therefore forces all the projected left images from one cusp into a *single* extremal pure right neighborhood.

Enumerate j paired sites and the marked split within that target. The right signed score is |N[R]|+|N[A]| together with any missing extra lifts at uS and Y, where R consists of the full marked set and A is its paired subset. The predecessor restrictions on uT^(−εi) and the three-step exposure requirement are those of mixed-terminal-sixty-six.md. Only equal integral matrix coordinates are used to reject a candidate, so each rejection remains valid at the finite modulus.

| Pure component size | j | Maximum score | Markings after distance exclusions | At or below budget | Also pass exposure |
|---|---:|---:|---:|---:|---:|
| 6 | 8 | 33 | 1,320 | 0 | 0 |
| 9, first shape | 8 | 33 | 373,383 | 8 | 0 |
| 9, second shape | 8 | 33 | 373,469 | 8 | 0 |
| 8, first shape | 9 | 37 | 53,862 | 78 | 0 |
| 8, second shape | 9 | 37 | 53,862 | 78 | 0 |
| 6 | 11 | 45 | 6 | 0 | 0 |

Finally j=16 with pure sizes 1+1 has maximum signed cusp cost 61 and all cusp centers are within 18 of the split. Choose five centers within eight of that split, possible by taking the first five in a rooted traversal of its connected two-step graph. Their left rotations cannot reach either cusp right neighborhood because 8+1+18<28. A singleton right neighborhood has four positions and diameter two. No such neighborhood receives a selected rotation from each cusp because 46−16>2. Reflection exchanges the two cusp groups, so at most one of the two singleton neighborhoods can receive rotations from the chosen five. One escapes and supplies the required two signed positions. This finishes all thirteen residuals.

Run `node verify-mixed-terminal-70.cjs` to reproduce the partition and transfer counts and all 332 shortened-word certificates. Its independent prerequisites are the finite archive and the length-50 principal and opposite-cusp certificate.
