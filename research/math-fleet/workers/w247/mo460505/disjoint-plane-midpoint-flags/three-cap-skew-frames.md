# A reciprocal three-color law for skew lines and an exact two-pencil calibration

In the all-cyclic case fix skew physical lines e and L. For y on L the forward mark is i on e if y belongs to T_i(e), otherwise blank. The reverse marks classify points of e relative to L. The [six-plane frame theorem](skew-line-six-planes.md) describes their physical meaning and their original reciprocal restrictions.

## Seventy-two additional signatures force seven common directions

Suppose p,q on L both have color i and its third point r has a different color j. Let k be the remaining point of e. Both kp and kq have color j, by the Pasch pairing rule. If the reverse mark at k equals r then r,kp,kq are collinear in T_j(e). By the [monochromatic-line construction](three-cap-seven.md) this gives a seven-direction overlap. The earlier reciprocity law also says that k marks r exactly when j does. Both marks are therefore forbidden under the six-direction cutoff. This applies with the two lines interchanged.

There are 4,096 ordered labeled signatures with three marks or a blank at each of six positions. The earlier reciprocal law permits 2,548. Excluding a monochromatic original line on either side leaves 2,461. The additional rule leaves **2,389**. Every one of those passes all cap tests on the seven original core points in each of the six local physical planes.

For that last assertion, each point y on L and its three joins with e receive their four colors from an actual cyclic STS(13) on e,y. There are eleven different such four-color vectors. In the plane on k,L the seven core points are k, the points of L, and their three products with k. They have the original line, the three joins and the optional Pasch-marked line. The three joins automatically respect the cap T_j(e) together with the other two points of e. When present the marked line tests one point of L and two entries from the other forward frames. The [verifier](three-cap-skew-frames.cjs) determines whether forward frames can support all three reverse marks at once and checks the analogous restriction in the opposite direction.

## Conditional frequencies at the joining physical line

For i on e and y on L, write f for the line iy. The local planes R on e,y and S on L,i are distinct planes of its pencil. Conversely, choose ordered distinct i,y on f and ordered distinct R,S on f. The five possible e through i in R other than f and five possible L through y in S other than f give 25 skew line pairs with this marked cell. Every ordered skew pair has nine cells.

When the local Pasch degree of f in R is one (low), the five choices of e make y blank, self-marked by i, or marked by another endpoint with multiplicities 2,2,1. When f has degree three (high) the counts are 2,0,3. The verifier checks all ordered endpoint pairs in the cyclic model. More generally, in either STS(13) there is at most one local Pasch in which a specified pair i,y consists of opposite vertices. Let h_iy count such Pasches in the full geometry. Each supplies two base lines through i marking y with i. Hence the total of mutual marks over all ordered skew lines is
$$
\sum_{i\ne y}4h_{iy}(h_{iy}-1).
$$
The two opposite Pasches have to come from two different planes on f, with two choices of marked base line at each end. In the cyclic case h_iy is precisely the number of low planes on f.

Let t_f count the high planes on f, and take expectations over the 2,926 physical lines. Write v=E[t(t−1)]. Each cyclic plane has thirteen high and thirteen low lines, so E[t]=13/2. On a physical line the average ordered high-high and low-low counts both equal v. The average of each ordered mixed count is 78−v. Combine the two enumerated local three-way frequencies to obtain all fifteen unordered cell frequencies for the two sides, distinguishing low-blank, low-self, low-other, high-blank and high-other. The factor six in the replay orders the two distinct endpoints of f.

## Two positive exact measures

Each of the six frames records its four colors, the three local degree marks of the joining lines, the base line degree and three tests for commuting pairs of base endpoints at the external point. The actual cyclic model supplies 32 different such vectors. Eight coarse types are distinguished by base degree, presence of the Pasch mark, number of colored joins, number of high joining lines, and number of commuting pairs. Each high or low base has four of these types, accounting for all ten exterior points, with multiplicities 3,3,3,1 in both cases.

Each exterior point belongs to sixty lines skew to e. Each pair of exterior points from different planes on e determines one skew line, while points from the same plane on e determine none. Thus v fixes all eight one-frame counts and thirty-six pair counts of the coarse types on one side, averaged over physical e. Symmetrize over the two directions. With the normalization of 2,600 skew L per e and the fifteen cell counts above, this gives sixty exact moment equations.

The [positive rational measures](three-cap-skew-measures.json) solve all sixty equations. Each listed six-tuple passes the reciprocal laws, all six local core-cap tests and the [two-commutation obstruction](skew-line-two-hulls.md). At v=36 the certificate uses 46 tuples with columns of rank 46 modulo 1,009. At v=78 it uses 24 tuples. The [replay](three-cap-skew-frames.cjs) reconstructs each actual local frame, checks every tuple and sums all weights using arbitrary-precision integers. Its [receipt](three-cap-skew-frames.json) records both ranks and denominators.

Convex combinations cover 36≤v≤78, including the interval 36≤v≤65 permitted by the [35-Pasch bound](three-cap-product.md). The endpoint v=78 checks the relaxation outside that narrower physical range. The distributions establish compatibility of the specified local tests and moment equations. They leave the full common-plane and global incidence conditions to be imposed.
