# Four equal antipodal chords cannot share a midpoint in the one-rare nineteen problem

Suppose nineteen distinct planar sites have nine distances, at most one of which occurs on at most nineteen pairs. No eight of the sites are concyclic and centrally symmetric. In particular, no four diameters have the same midpoint.

For arbitrary four antipodal pairs, their internal chord count is at most nine. The seven- and eight-chord strata, and all smaller strata, are excluded by the same core results cited below. In the remaining nine-chord stratum their antipodal chord is automatically the largest distance of the whole board, since the core already supplies every length. It therefore suffices to consider four primary diameters.

The endpoint bound uses the independent thirteen-endpoint proof at 6912518a811efbe27b88fc622c15dcee6915d794 and its complete audit at 9290e700a990a5d60895f572bfc05dfe0f39fe2c, together with the previously closed higher endpoint counts. These immutable certificates precede the present antipodal-core argument.

The primary endpoint exclusions in this run bound the number of diameter endpoints by twelve. Four common-midpoint diameters would have eight distinct endpoints, with at least seven other sites having no diameter contact to any site in the board. In particular they are clean relative to these eight pins. The geometric and finite reductions below prove that there are at most two clean sites outside the pins. This is a contradiction. The conclusion applies directly to every surviving primary twelve-endpoint search.

The source chain is as follows.

- primary-four-midpoints-seven-impossible.md excludes the seven-chord stratum; the eight-site six-distance theorem excludes lower strata.
- primary-four-midpoints-eight-impossible.md excludes the eight-chord stratum.
- primary-four-midpoints-nine-rectangles.md reduces the full nine-chord stratum to two concentric rectangles with parallel sides.
- primary-four-midpoints-cross.md puts every clean site on the two common perpendicular reflection axes. A clean circle point was excluded separately in primary-four-midpoints-axial.md.

## Homogeneous algebra for the cross

Write the pin coordinates as (±a,±b) and (±c,±d), with a,b,c,d positive and a²+b²=c²+d²=T. Their nine squared levels have non-diameter part
$$
 4U, 4(T-U), 4V, 4(T-V), 2T+2Z+2W, 2T+2Z-2W, 2T-2Z+2W, 2T-2Z-2W,
$$
where U=a², V=c², Z=ac and W=bd. Thus Z²=UV and W²=(T−U)(T−V). All five homogeneous variables T,U,V,Z,W are positive. The eight levels above are distinct, positive and shorter than 4T.

A noncentral clean observer on the horizontal axis has four distinct spoke values L1,L2,L3,L4, with the first pair at the first rectangle and the second at the other. Their sums agree. Let S=L1+L2−2T=2r², X=L1−L2 and Y=L3−L4. Then
$$
  L1+L2=L3+L4,quad X²=8US,quad Y²=8VS,quad XY=8ZS.
$$
The same equations cover a vertical observer by exchanging the coordinate axes in the complete core. The earlier circle exclusion gives S−2T≠0, and r≠0 gives S≠0. The two rectangle signs can be reversed simultaneously, so choosing L1's label smaller than L2's leaves all 28×6×5=840 distinct ordered assignments, with all four labels different.

primary-four-midpoints-cross-algebra.cjs lifts the linear equation and five quadratic equations to homogeneous degree three in the five variables. It forms the degree-three and degree-four quotient spaces exactly over the rationals. Kernel elimination by multiplication is iterated for the nonzero linear forms S, S−2T, each realized squared length and each difference of two lengths. The same operation on positive coordinate sums is valid because T,U,V,Z,W are positive. Every appended relation thus vanishes on the physical locus. An empty degree-three or degree-four space excludes the assignment since T is nonzero.

The four primary-four-midpoints-cross-seeds-N.json receipts partition all 840 assignments. Exactly 828 are excluded. The twelve remaining fibers all have equal degree-three and degree-four dimension, eight of dimension one and four of dimension two. The established exact projective-algebra code builds commuting multiplication matrices, checks the invariant surviving subspace, and expresses the normalized variables in a finite field. All twelve supporting polynomials are linear or irreducible quadratic. The full data are in primary-four-midpoints-cross-fields.json.

The spectral procedure returns cumulative normalized coordinate sums. The grader first takes consecutive differences to recover T,U,V,Z,W. This distinction is explicitly implemented in the source. In the resulting field use transformed plane coordinates (ax,by). The pin locations are (±U,±(T−U)) and (±Z,±W); the squared metric is ΔX²/U+ΔY²/(T−U). An axial candidate has a nonzero transformed coordinate (Li−Lj)/4 for two distinct non-diameter levels. The grader enumerates both signs on both axes, plus the center, rejects circle points, and checks every spoke exactly against the eight allowed non-diameter levels. This exhausts all clean points by the cross theorem. Each of the twelve fibers has exactly two candidates in total. They pass the pairwise distance test, though that stronger check is unnecessary for the upper bound.

If the configuration has a noncentral clean site, rotating the axes puts it in one of the 840 seed cases and the final bound is two. If it has none, only the center can be clean. Hence every case has at most two clean sites, whereas the primary endpoint bound requires seven.

Replay all algebra and field grades with `node primary-four-midpoints-cross-fields.cjs`. The output covers the 840 ordered assignments, including empty cases. The separate four seed files give the same partition and the field JSON contains its twelve survivors. These are ordinary exact computations. The unsolved Lean root is unchanged.
