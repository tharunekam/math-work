# The signed lattice of physical direction sections

Fix a point x of a full 133-point geometry. Orient the two endpoints different from x on each of its 66 lines. For each of the 1,320 physical planes Q missing x, record +1 or −1 on each of the thirteen directions meeting Q according to its endpoint, and zero on the other directions. Write M for the 66-by-1,320 matrix of these columns.

**The columns of M generate the full integer lattice.** Indeed, the [integral point-incidence theorem](../incidence-smith/README.md) identifies the physical plane lattice with the integer point vectors having coordinate sum divisible by thirteen. The map from the 133 point coordinates to the 66 differences of oriented endpoint coordinates is surjective even on that lattice: realize the requested differences first, then adjust the coordinate of x. It sends every plane through x to zero and each remaining plane to its signed 13-section. In particular, modulo two the ordinary unsigned physical section indicators span all 66 direction coordinates. This also proves that the signed columns generate modulo every prime, including thirteen.

**Exact second moments.** The matrix of physical plane columns has row Gram matrix 130I+13J. The endpoint-difference map kills J and has row Gram matrix 2I. Consequently M Mᵀ = 260I. For the unsigned section matrix U there are 260 occurrences of each direction. Every two distinct directions occur together in 48 columns, with each of the four sign pairs occurring twelve times. Their endpoints span thirteen planes, exactly one of which contains x. Thus U Uᵀ = 212I+48J. The binary row code has dimension 66 and every weight is divisible by four, since each row has weight 260 and every pair overlaps in 48 positions.

## A lifted cap and its odd sections

Let A be any k-point arc of the direction design, so no six-point block meets it in three. Lift A to the set V of both physical endpoints of its k directions. Then V is a cap of size 2k in the original triple system. If a line through x has two selected endpoints its third point is x. An exterior line with three selected endpoints in distinct directions would span with x a plane whose direction six-block meets A three times.

Write nⱼ for the number of planes Q missing x whose section meets A in j directions. The physical intersection with V has the same size, and j≤6. A seven-point cap in a Steiner triple system on thirteen points is impossible: its 21 pairs require 21 lines meeting the cap twice, whereas each of the six outside points can serve at most three such pairs. A larger cap would contain a seven-point one.

The exact moments are
```
sum n[j]           = 1320
sum j n[j]         = 260 k
sum C(j,2) n[j]    = 48 C(k,2)
sum C(j,3) n[j]    = 8 C(k,3).
```
For the last identity choose three distinct directions of A. Their three chosen endpoints cannot be collinear and no plane through x contains all three. Each of the eight possible choices therefore spans a unique plane missing x. The eight planes are distinct since each contains at most one endpoint on every direction.

There are at least 16k/5 planes with odd j. For any y in V, at least one plane through y has odd intersection with V, since the physical point indicator of y is the binary sum of some planes through y by the [local reconstruction theorem](../incidence-smith/README.md). The total number of odd planes through y is even: each point distinct from y shares thirteen planes with y, while y is in 143 planes, and V has even size. On any physical line through y the number of incident odd planes is even as well. Every point of that line is counted thirteen times, and every point outside it is counted once by the planes through the line, giving the even total size of V modulo two. Consequently the odd planes through y give a nonempty even covering by blocks in the direction design at y. Any one of these six-point blocks needs at least six other distinct blocks to cover its six directions evenly. Thus at least eight odd planes contain y. Every plane through x meets V evenly, and every odd plane contains at most five points of V. Counting incidences with the 2k selected physical points gives the estimate. The count is also divisible by four by the binary code calculation above.

For a hyperoval of fourteen directions, at least **48** of the 1,320 physical 13-sections have odd intersection with it. At least **98** sections meet it in four or more and at least **28** meet it in five or more. The last two integral bounds follow from the displayed moments and j≤6 by the exact rational audit below. In particular these restrictions apply at every exterior root in the nonsingular [spectral saturation case](split-arcs.md). For an eleven-point orbit arc the same parity estimate forces at least 36 odd sections.

[Exact rational moment audit](arc-moment-bounds.py)
