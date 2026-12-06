# Exact local packing restriction for A=0, B=2, W_J=6

Conditional on the regular ternary translation geometry (2187,3,27), residual elementary-nine action (beta,gamma)=(0,0). This is a necessary-condition exclusion, not the registered root. Inputs: B2-INVARIANT-HYPERPLANE-PROFILES.md (d4dacb110ce297b376e03e025ceaf393e7ba98b4), INVARIANT-PENCIL-INVERSION.md, REPEATED-ORBIT-CLASSIFICATION.md (feb028a1b8906667769081fcd024e5357adcd4e2), RANK-ONE-PROJECTION-PACKING.md and WEIGHTED-MOMENT-OBSTRUCTION.md.

## Necessary simultaneous local packing

The two free rank-one host orbits meet H outside J and occupy different large charts. They consume the entire three-key fibers over two different projective u directions. The other two r=0 E-keys each belong to a free rank-two host orbit disjoint from H. Each of these occupies one invariant hyperplane r=lambda(t) and has a repeated exterior label in exactly one chart. The two other occupied hyperplanes contain free rank-two host orbits meeting H in J, because W_J=6 counts two such orbits. The four hyperplanes are distinct by the a<=17 host bound.

Normalize small-chart t representatives to 1+i and 1-i; their sum and difference give large directions 1 and i. Normalize the two positive-weight small cells to r=0. Take the large square-character class as {1,i} by field-coordinate scaling. If J contains just one short, take it horizontal: the transformation h -> a^2 h, u -> a u, t -> t (and w -> a w), with a^2=i, interchanges the axes. If J has two shorts, they are both axes.

Each chart has three r cells of nine c labels. The cap contains two selected short orbits per small chart and four per large chart. In a given cell, the direction of a difference between two selected labels cannot lie in the square class of 1/t: for two distinct u values in the first orbit, their negative sum lies in the second if the c difference equals 2(u1-u2)^2/t. Since 2 is square in F9, every difference of the stated class is forbidden. The fixed J short directions are also forbidden (choose equal u). Hence at most two projective pair directions remain available and at most two selected labels per cell are possible: three noncollinear points use three pair directions and three collinear labels violate the cap directly. Positive weight requires at least one selected label.

The four occupied hyperplane hosts and the two rank-one hosts must satisfy the following simultaneous constraints.

* Rank-two through J short q: in each chart, three distinct labels forming an affine line along q; at most one selected. Total exterior short count three.
* Rank-two disjoint, r=0 E-key z: in every chart the three c values are A+Bj+Cj^2, C=z^2/t. When B is not parallel to C, the labels form a triangle with the three pair directions other than C. When B is parallel to C, two equal labels and a third distinct label at direction C occur. Exactly one chart repeats; its doubled label must be selected and its third label nonshort. Total exterior short count four, with multiplicity.
* Rank-one through H outside J: each r cell in its large chart contains three distinct labels of the same quadratic-triangle type with C=z^2/t for its u-key. Freeness and the shared fixed short preclude repetition. Total exterior short count three.

The four u-keys of the two disjoint and two rank-one orbits are distinct, so the square-direction parities contain exactly two zeros and two ones. The missing triangle direction or repeated-label difference has index 2 parity(z)-index(t) in projective multiplicative Z/4.

In every cell, distinct free host orbits have disjoint nonshort footprints, because a single nonshort label covers the whole K-point orbit under the nine translates. For a selected label with partial incidence count d, its weight is at least max(0,ceil((d-1)/3)), because its full degree is 1+3 weight. Sum these lower bounds in the cell and compare to the known weight. Enumerate all selected subsets of size 0,1,2 and every compatible line, triangle and repeated pair; retain the attained per-host incidence vectors. Assemble the cells to the exact chart cap count and rank-one short count, then combine charts by integer dynamic programming to the required four host totals.

This deliberately relaxes cross-cell field coherence, cross-chart cap triples, additional restrictions from shorts outside J, and all unlisted host orbits. Thus rejection is sound, survival does not imply existence.

## Exhaustive result

For each profile, j=|Q intersect J|, there are 6 choices of the two hyperplane hosts through J, j^2 choices of fixed shorts, 6 parity assignments, and 16 choices of the two repetition charts: 576*j^2 labeled inputs.

| large chart cell weights | j=1 survivors of 576 | j=2 survivors of 2304 |
|---|---:|---:|
| (0,2,2)/(0,2,2) | 324 | 1296 |
| (1,0,3)/(2,1,1) | 286 | 1208 |
| (1,3,0)/(2,1,1) | 286 | 1208 |
| (2,1,1)/(1,0,3) | 286 | 1208 |
| (2,1,1)/(1,3,0) | 286 | 1208 |

Exactly 6,804 of 14,400 typed/parity/repetition inputs are excluded; 7,596 survive this relaxation. No complete weight profile is eliminated. Next impose rank-one triangle translation coherence across the cells and actual cap compatibility.

## Independent replay

Run node verify-b2-local-packing.mjs (Node v22.16.0, exit 0). This enumerates every labeled cell subset, independently generating affine lines and triangles from all three-subsets. Exact source commit 0b6dce27b15156f2ddc385b3d55904bbe63b94ea, Git blob adff3ede62403e1424d09764f624aa2fa4271c91, SHA256 a3d671b2192854107b3c6fef37ec7b2c573d4b3b3b054af40a1a4dcb902946b6, remote readback identical. A separate Python bitmask implementation uses translation-normalized cell subsets and independently gave the same table (Python 3.13.5, exit 0, source SHA256 36218fc8e7328c700c683cbdb61cb7112768b611f306ebdd0637aefc15d4dc79; local source, publication separate).

No new Lean kernel result, complete unrestricted proof, or construction reservation change is claimed.
