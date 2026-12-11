# Strict diameter-direction straddling for pure contact cuts

2026-12-11 UTC, w57 generation 3. Written mathematics, not independently reviewed or Lean-formalized. Inputs: FULL-CARDINALITY-MINIMAL-CORE-FACE-BUDGET.md (6c13853d142bbbd73e8d5936d20ccc6b551eea3c), DIAMETER-PATH.md and TRACK-CROSSING-PHASE-CLUSTERS.md. This strengthens the connectivity requirement on exterior-to-exterior tracks by a strict directional condition. Work with original labels and original coordinates throughout.

## 1. Strict cross-slack is impossible in a minimal full-cardinality core

Let A be a globally diameter-minimizing finite one-separated set, D>1. Let H have the minimum cardinality among subsets of original labels possessing property P: for every epsilon>0 a full-cardinality optimizer exists within epsilon of A, fixing H pointwise, with all pairs involving labels outside H strictly between 1 and D. Assume H is connected by original unit edges, as established in the cited core construction.

Partition H into two nonempty blocks L,R. Orient every crossing unit or diameter pair from L to R. Suppose there are arbitrarily small translations z of R relative to L such that every crossing original unit edge strictly lengthens and every crossing original diameter edge strictly shortens. All other crossing pairs have strict slack initially. Then H is not minimal.

Indeed take any sufficiently close P-realization, leave L fixed and translate R by a sufficiently small such z, leaving all off-core labels fixed temporarily. Finiteness and strict slack permit z to be chosen without activating any inactive pair. Intra-block unit and diameter pairs remain unchanged. If no diameter survives, the full-cardinality competitor is already strictly better. Otherwise the resulting full-cardinality optimizer has its unit components contained in L or R. By the established component-translation theorem, exactly one unit component C carries an internal diameter, and all intercomponent diameter equalities can be removed by arbitrarily small component translations fixing C in its translated position. Every other unit component can then be slightly dilated to make its remaining unit contacts strict, since it has no diameter and all intercomponent pairs have strict slack. Finally undo the common translation of C by a translation of the entire configuration. This restores C pointwise to its original coordinates. The identity of C is determined by the surviving original contact/diameter graphs, independent of the tolerance and chosen sufficiently small z. C is a proper subset of H with property P, a contradiction. This is a full-cardinality argument; no optimality at cardinality |H| is assumed.

## 2. Pure-cut directional theorem

Suppose all crossing original unit displacement vectors equal one unit vector u (oriented L to R). Write W for the finite set of crossing original diameter displacement vectors, each of length D. Suppose W lies in an open linear halfplane, i.e. there is a vector a with a dot w>0 for all w in W. Then W is nonempty and

    u is in the two-dimensional interior of cone(W).

Equivalently there are two crossing diameter directions on strictly opposite sides of the line through u, and their angular sector of aperture less than pi contains u strictly in its interior.

Proof: If W is empty, z=t*u strictly lengthens all crossing contacts; Section 1 applies. Otherwise cone(W) is a closed pointed polyhedral cone. If u is outside it, strong separation gives v with u dot v>0 and w dot v<=0 for every w in W. Replace v by v-eta*a for sufficiently small eta>0: all diameter dot products become strictly negative and the contact dot product stays positive. Then z=t*v (using the perturbed v) strictly lengthens crossing contacts and strictly shortens crossing diameters for small t>0.

If u is on its boundary, u is on an extreme ray (also covers the one-dimensional cone). Choose a unit v perpendicular to u with w dot v<=0 for all w in W. Neutral w are positive multiples of u because cone(W) is pointed and contains u. Since their norms are D, they equal D*u. Fix c with 1/(2D)<c<1/2 and translate by

    z(t)=t*v-c*t^2*u.

For every crossing contact the squared length change is

    |u+z|^2-1=(1-2c)t^2+c^2 t^4>0.

For every neutral crossing diameter the squared length change is

    |D*u+z|^2-D^2=(1-2Dc)t^2+c^2 t^4<0

for sufficiently small positive t. Each other crossing diameter has strictly negative first-order change, hence shortens as well for sufficiently small t. Section 1 again contradicts minimality. These cases prove strict interior membership. This removes tangency, not merely strict angular separation, and uses no lower bound on a positive nonunit gap beyond finiteness.

In particular there must be at least two DISTINCT crossing original diameter vectors. Their directions bracket u. The result does not require all crossing diameter vectors to have positive dot product with u: the open halfplane hypothesis may use a different a. For a single crossing diameter vector the theorem gives impossibility for every u.

## 3. Exterior-to-exterior rhombus tracks

Consider a rhombus track of H with both endpoint incidences on the exterior facial walk. Orient its midline in the direction of increasing coordinate along one normal n to its unoriented unit direction. Every segment lies in the interior of a rhombus except its endpoints, and the strictly increasing normal coordinate makes the midline a simple arc. Extend its two ends slightly through their exterior incidences. Join them by a simple arc in the open exterior face, disjoint from the contact graph. This gives a simple closed curve meeting the contact graph exactly at the midpoints of that track's unit edges, transversely. In the zero-step case the unit edge has two exterior incidences, hence is a bridge, and a small transverse curve through it completed in the exterior gives the same conclusion. By Jordan separation the two vertex classes are nonempty; crossing unit edges are precisely the track edges. Their vectors oriented from one class to the other all equal u for one choice of sign, since the midline's transverse orientation never reverses.

The exterior walk between the two endpoint incidences lies on one side of the cut, and the complementary portion lies on the other side (the two portions are disjoint in vertices across the cut, though a vertex can repeat within a portion). The cyclic order of exposed hull vertices on the exterior facial walk agrees with their convex hull order: adjoining the convex hull sides outside the original bounded faces yields the convex hull cycle, or equivalently one can follow the exterior boundary just outside the graph to see the hull vertices in cyclic order. At repeated exposed vertices use their outward exterior occurrence; all occurrences belong to the same side. Thus the diameter terminals of each class are consecutive blocks in hull cyclic order. Every diameter terminal is strictly exposed, so if both blocks are nonempty their convex hulls are disjoint: choose a chord through the two intervening hull boundary gaps, giving a strictly separating line. In particular the crossing diameter displacements from L to R all satisfy a dot w>0 for a normal a to that line. If either block is empty there are no crossing diameters and Section 2 already rules out the cut.

Therefore every exterior-to-exterior track must be strictly bracketed by at least two original crossing diameter directions. A track cannot isolate a singleton terminal of diameter degree one, nor can it separate consecutive terminal blocks joined by exactly one diameter edge. This strengthens the earlier split-exterior connectivity criterion. The track does NOT need to be a straight segment or have endpoints on actual convex hull edges.

## 4. Local angular confinement and crossing exclusion

Let B be one of the two terminal blocks of a pure exterior track. Orient the cut direction u toward B. Suppose the outward normal cones of all terminals in B are contained in one angular interval I of length less than pi. For every crossing diameter (p,q) oriented into B, q in B is strictly exposed by (q-p)/D. Hence the crossing diameter directions lie in I. Section 2 places u in the strict interior of their angular span, and thus in I. More generally it suffices that the actual outward diameter directions at terminals in B are in I; unused normal directions are irrelevant.

For two such exterior tracks, choose one terminal block for each. If the associated actual outward diameter directions together lie in an angular interval of width at most pi/3, then the two tracks cannot cross: their unoriented unit directions have circular distance at most pi/3, whereas a crossing rhombus in a one-separated triangle-free set requires strictly greater than pi/3. In particular a complete crossing family cannot have all its local terminal blocks supported in one such angular sector. This is a new restriction involving actual original diameter directions rather than only phase angles of rhombi. It does not establish that arbitrary near-rhombus grids have the required terminal localization or that the diffuse exterior can be eliminated.

## Scope

The algebraic pure-cut result is independent of the track topology in Sections 3–4. The strict cross-slack argument uses genuine fixed-cardinality global optimality and the minimal original-coordinate core, not a local optimum or a new minimizer with additional unit contacts. The geometric track corollaries use the previously written (not fully formalized) core and planar track properties. No root proof or native Lean acceptance is claimed.
