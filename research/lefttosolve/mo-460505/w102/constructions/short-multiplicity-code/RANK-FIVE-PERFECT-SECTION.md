# The rank-five upper endpoint forces a perfect ternary code

In the regular ternary host model, a five-dimensional vector subspace \(K\) has \(W(K)\le51\). Equality forces a projective eleven-cap in \(K\) whose 55 secants partition the remaining 110 points into pairs. Outside \(K\), every short has weight at most three, and **each of the four quotient fibres contains at most two weight-three shorts**. Consequently there are at least 36 positive shorts globally and at most 19 shorts of weight at least three if this endpoint occurs.

## The eleven-point section

Use the counts \(a,b,c,d\) for selected host intersections with \(K\) of vector dimensions \(3,2,1,0\). Here \(d=0\) by ambient dimension. If \(W=51\) and \(n\) shorts lie in \(K\), count all and short incidences by
\[
 13a+4b+c=121+3\cdot51,\ \ a+b+c=109,\qquad
 n+153\le4a+2b+c.
\]
At least \(t=\max(0,n+153-4a-b-c)\) crossing lines are secants, with \(t\le b\) and \(6a+t\le\binom n2\). Eliminating \(b,c\) gives \(b=55-4a,\ c=54+3a,\ n\le11-a,\ t\ge n+44-3a\). Hence \(6a+t\ge n+44+3a\), whereas \(\binom n2<n+44\) for \(n\le10\). Thus \(n=11,a=0,b=55,c=54,t=55\). [Original flat bounds](../WEIGHTED-CAP-SECTIONS.md)

Every pair among these eleven shorts lies in its own crossing host, meeting \(K\) in that secant. The two nonshort interior points of distinct secants are disjoint, and their 110 points exhaust the complement. The 54 remaining hosts meet \(K\) at single shorts, since the section has \(11+153=164=2\cdot55+54\) short incidences. Every one of the eleven shorts is therefore incident with ten secant hosts and exactly \(3w_i-9\) point-intersection hosts. In particular they have positive weights \(w_i\ge3\).

Any four of the eleven vectors are linearly independent: four coplanar cap points would have intersecting opposite secants at a nonshort. Use their representatives as the columns of a parity-check matrix. It has rank five by the [rank-four weight bound](RANK-FOUR-WEIGHT-38.md). Each nonzero syndrome is either a scalar multiple of a column or a combination with two nonzero coefficients in a unique pair of columns, by the secant partition. Thus this is a perfect radius-two ternary length-11 code of dimension six. Its distance is exactly five: the minimum is at least five by four-column independence, and a code of distance six would let a received word three coordinates from zero and all other codewords be outside all radius-two balls. The internal geometry is attainable in isolation. An example takes the five coordinate columns together with
\((1,1,1,1,0),(1,2,1,0,1),(0,1,2,1,1),(1,0,2,2,1),(1,2,2,1,2),(1,1,0,2,2)\).
The 110 complementary points and all 330 independent four-subsets can be checked directly from these coordinates.

## Weight three and the four fibres

For an exterior short \(x\), let \(A_x\) be the set of the eleven section axes paired with \(x\) in an ambient selected host. Distinct hosts through \(x\) contribute disjoint subsets of those axes. Each contributes one or two, so \(\lvert A_x\rvert=1+3w_x+e_x\), where \(e_x\) counts incident secant hosts. Consequently \(w_x\le3\). At weight three there are two possibilities. Either \(e_x=0\) and \(x\) misses one section axis in its neighborhood, or \(e_x=1\) and \(x\) is paired with all eleven.

Normalize two distinct exterior short lifts \(x,y\) in the same fibre with respect to \(V/K\). The difference direction lies in \(K\) and is nonshort by the cap condition. Let \(p,q\) be the unique section pair on its secant, so \(y-x=\alpha p+\beta q\) with both coefficients nonzero. If \(p\in A_x\) and \(q\in A_y\), their indicated hosts share \(z=x+\alpha p=y-\beta q\). This point is nonshort on the line through \(x,p\), so those two hosts coincide. It must be the unique secant host for \(p,q\) and contains both \(x,y\). The same holds with \(p,q\) interchanged.

Consider two weight-three shorts in one fibre. If one has all eleven neighbors, at least one of the two crossed pairings just described occurs. The second short must then belong to the first short's unique secant host. Such a host contains just two exterior shorts; hence a fibre containing this type can have at most two weight-three shorts.

Otherwise each weight-three short in the fibre misses exactly one section axis and is on no secant host. For each pair \(x,y\), both crossed pairings must fail. Since each misses one axis, both miss the same endpoint \(p\) of their difference secant. Thus, if there were three such shorts, they would all miss the same \(p\). Modulo \(\langle p\rangle\), the ten other column directions form a projective cap with distinct points because any four original columns are independent. Every difference of the three projected lifts points in this cap; none projects to zero. Noncollinear affine points would determine three distinct collinear projective difference directions, contradicting that cap. Hence the projected lifts are collinear with one direction \(\bar q\). All three unprojected differences lie on the one projective secant \(pq\), and none can point in \(p\) or \(q\). They have at most two directions. Three noncollinear affine points always determine three directions, while three collinear shorts are forbidden. This excludes the triple.

There are four quotient directions and outside weight \(108-51=57\). With at most eight weight-three shorts and all others of weight at most two, outside positive support is at least \(\lceil(57-8)/2\rceil=25\). Together with the eleven section points this gives 36. If the total second moment attains its abstract extremum 432, the [unique profile](EXTREMAL-PACKING.md) has 33 positives and all weights divisible by three; thus every rank-five section then has weight at most 48 and the associated code satisfies \(d_2\ge60\). The section result does not assume uniqueness of the perfect code.
