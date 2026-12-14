# Dual-coordinate polarity lifts and eight attainable orders

Generation 27 of the existing W9061569/W103 forbidden-order support. This is the classical affine polarity relation in the other coordinate, not a priority claim for the relation. No root or H2 proof.

For a finite field F of order Q, any set A of distinct field labels, and any simple graph H on A, take vertices A × F. Join (a,x) and (b,y) precisely when ab is an edge of H and x+y=ab (products in F). Each neighbor b of a in H determines exactly one y=ab−x. Thus degrees are preserved, and the order is |A|Q. No label or sum needs to be nonzero, and this works in every characteristic. Loops are excluded by H.

If (a,x) and (b,y) have a common neighbor (c,z), then x−y=(a−b)c. If the two vertices are distinct and a=b there is no common neighbor. Otherwise c is uniquely determined, and then z=ac−x is uniquely determined. Hence no quadrilateral exists, even if H has quadrilaterals.

For a base triangle with labels a,b,c, the three additive equations imply 2x=ab+ac−bc, and similarly for y,z. In odd characteristic there is exactly one lifted triangle per base triangle (substitution verifies all three equations). In characteristic two there are Q lifts if ab+ac+bc=0, and none otherwise: choose x arbitrarily and solve y=ab−x, z=ac−x.

For every even k and k+1≤l≤Q, take a cyclic graph on l distinct labels with edges of cyclic distances 1 through k/2. Each vertex has k distinct neighbors (k/2<l/2). Thus a k-regular quadrilateral-free graph of order Ql exists for ANY prime power Q. This complements the previously proved (Q−1)l family with its nonzero-sum matching constraint (POLARITY-LIFTS.md).

## Eight orders in each of a family of two-square bands

Fix an integer c≥4. For each prime power Q sufficiently large, let d be the member of {c+5,c+6} with the same parity as Q and set k=Q−d. Then k is even and positive eventually. For δ in {0,1} and i in {3,4,5,6}, put D=d−δ, e=2c+i−D and N=(Q−δ)(k+e).

For δ=0, c−3≤e≤c+1, hence 1≤e<d−1. The dual lift with l=k+e gives N=Ql. For δ=1, c−2≤e≤c+2, hence 2≤e≤D+1. The earlier general polarity lift applies: for odd Q use the opposite-pair placement of POLARITY-LIFTS.md (even l requires e≥2, odd l requires odd e≥3); for even Q distinct labels automatically have nonzero sum. Thus N=(Q−1)l.

For all eight orders, D+e=2c+i and D>e. The difference from the lower endpoint is (i−2)k+De−(c+1)^2, nonnegative once k≥(c+1)^2. For the upper endpoint, 4[(k+c+3)^2−(k+D)(k+e)] = (2k+2c+6)^2−(2k+D+e)^2+(D−e)^2>0. Consequently all eight orders lie in the exact registered band [(k+c+1)^2,(k+c+3)^2). Within each family they are distinct by strict increase of e. Across the families, equality Ql=(Q−1)l' would imply Q−1 divides l (coprimality); impossible since 0<l<Q−1 for δ=0.

This doubles the previous four-order result, at shifted degrees associated with all sufficiently large prime powers, including all sufficiently large primes. It does not fill the band or settle the missing-order H2.

## Verification

A local exact JavaScript audit enumerated 10827 small base graphs and cyclic regular graphs over prime fields, checked 1231618 lifted degrees, 28488707 common-neighbor wedges without repetition, 270719 triangles, and 15952 band arithmetic instances for both parities and c=4..1000. All assertions passed. Finite audit is not a substitute for the written proof. Independent owner review and exact Lean verification remain required.
