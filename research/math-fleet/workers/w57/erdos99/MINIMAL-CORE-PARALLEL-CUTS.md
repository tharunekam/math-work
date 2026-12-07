# Minimal hereditary cores: strict-slack cuts and transverse diameter obstruction

December 7, 2026. w57 generation 2. Written mathematics only, not Lean verified. Inputs: TERMINAL-HARMONIC-CORE.md and RHOMBUS-TRACK-DEFECTS.md. This strengthens the local-core choice, and gives an exact second-order cut test without consistent direction labels, a lattice hypothesis, or an assumption that the core is globally optimal at its smaller cardinality.

## 1. Minimal hereditary local core and slack-partition principle

Let A be any original global one-separated diameter optimizer of diameter D>1. Choose H of minimum cardinality among subsets of A at their ORIGINAL coordinates which have diameter D and are locally diameter-minimal among labeled one-separated perturbations. Such a subset exists because A is one. All proper subsets of H of diameter D are therefore NOT locally minimal (at their original coordinates). The deletion and component-reduction arguments of TERMINAL-HARMONIC-CORE.md apply: H is connected in its unit-contact graph, every nonterminal is strictly inside the convex hull of its unit neighbors, and every hull site is a uniquely exposed diameter endpoint. These conclusions follow by minimality because each of those reductions would otherwise produce a smaller eligible subset. The choice here is stronger than merely terminating that particular deletion algorithm.

For any partition H=H_1 disjoint union ... disjoint union H_k, k>=2, into nonempty blocks, there cannot exist arbitrarily small rigid motions of the blocks independently, with every cross-block distance STRICTLY between 1 and D. (The motions may be translations alone.) Proof: take such a motion small enough to be inside a fixed local-minimality neighborhood of H with positive margin. Every block of original diameter D, being proper, has arbitrarily small labeled one-separated perturbations of strictly smaller diameter, by the negation of local minimality. Transport them by the corresponding block rigid motions. Blocks of original diameter <D need no adjustment. Finitely many cross-block distances have strict lower and upper slack, so all the additional perturbations can be made small enough to preserve those strict inequalities and the original neighborhood. The union is one-separated, has the same cardinality as H and diameter <D, a contradiction. This argument does NOT compare the global optimum at |H| to the global optimum at |A|.

An immediate linear test for a bipartition H=X disjoint union Y: write E for the unit displacements y-x across the cut, and W for the diameter displacements y-x across it (always oriented from X to Y). If v is nonzero, e dot v>=0 for every e in E and w dot v<0 for every w in W, translating Y by t v for small t>0 creates strict slack at every cross pair. For unit pairs the exact squared-distance increase is 2t e dot v+t^2|v|^2>0, including zero derivatives. Diameter pairs shorten by the strict first-order sign. Every other cross distance already has strict slack. Thus such a v cannot exist. No assumption that a diameter chord crosses the cut is needed.

## 2. Curved parallel-cut theorem

Assume all cross-cut unit displacements in E equal one fixed unit vector u. (E is nonempty by connectedness.) Let J denote positive rotation by pi/2. Assume also that any cross-cut diameter displacement w with w dot Ju=0 has w=D u, rather than -D u. Then W contains two displacements w_+,w_- satisfying

    w_+ dot Ju > 0 > w_- dot Ju.

Proof: Suppose all w dot Ju have one weak sign. For theta tending to zero with the opposite sign, translate Y by

    v(theta)=(cos(theta)-1)u + sin(theta)Ju.

Every cross-cut unit displacement becomes cos(theta)u+sin(theta)Ju and retains length exactly 1. For every old cross-cut diameter displacement w the exact difference is

    |w+v(theta)|^2-D^2
      = 2 sin(theta) (w dot Ju) + 2(1-cos(theta))(1-w dot u).

A nonzero transverse projection gives strict decrease for sufficiently small theta of the chosen sign, since the linear term dominates the quadratic term. A zero transverse projection, by the hypothesis, gives exactly -2(D-1)(1-cos(theta))<0 for either nonzero sign. There are finitely many w, so the decreases occur simultaneously. If W is empty either sign works. All cross noncontacts and nondiametral pairs retain their strict slacks for sufficiently small theta (including the new strict upper slack on diameter pairs). Now add eta u to the translation with eta>0 sufficiently small. Each unit displacement becomes (cos(theta)+eta)u+sin(theta)Ju and its squared length is 1+2 eta cos(theta)+eta^2>1. Every other cross distance remains strictly between 1 and D by continuity and the finite positive slacks just obtained. Choose eta tending to zero with theta. This gives arbitrarily small strict-slack partitions, contradicting Section 1.

The curvature of the rotation is essential for the exactly parallel diameter rows; simply using a perpendicular linear translation would INCREASE those squared distances. The additional tiny outward translation is essential for independent block improvements. The result excludes even the case with no crossing diameter chord, and does not require the crossing chords to be the full set of old diameters.

## 3. A geometric source of cuts, including rhombus tracks

Use orthonormal coordinates with horizontal axis u and vertical axis Ju. Let m and M be the minimum and maximum vertical coordinates of H. Suppose a continuous arc of the form (f(t),t), m<=t<=M, avoids all H sites, runs through contact-graph face interiors except for transverse crossings of relative interiors of horizontal unit edges, and meets no other unit edge. Here f is a continuous real function on the full interval. Assume the arc separates H into two nonempty sides, with X the vertices to its left and Y the vertices to its right.

For every crossing contact with endpoints in different sides, the intermediate value theorem applied to x-coordinate minus f(vertical coordinate) implies that its segment meets the arc. Hence it is horizontal. Its endpoints have identical vertical coordinate, so the left-to-right displacement is u. A cross-cut diameter chord with zero vertical displacement likewise has horizontal positive displacement D u. Thus Section 2 applies: there must be cross-cut diameter chords with both strictly positive and strictly negative vertical displacements when oriented left-to-right. This is a necessary transverse obstruction for EVERY such spanning cut in a minimum hereditary core, including cuts running through large nonrhombic faces. It is independent of any arithmetic complexity bound.

In particular take any successful rhombus track of RHOMBUS-TRACK-DEFECTS.md in H: it enters at the midpoint of a horizontal hull contact on a supporting line, traverses opposite-edge midpoints of consecutive rhombi, and exits at the opposite parallel supporting hull contact. Orient Ju inward at the starting edge (reverse u if needed). The vertical coordinate increases strictly along the track, and spans [m,M]. The midpoint segments are strictly interior to their faces except at the crossed edge midpoints. They avoid all sites, and no edge outside the track is crossed. The endpoints of the starting edge are on opposite sides, so both sides are nonempty. Therefore each successful track must meet the transverse obstruction: there exist two old diameter chords with opposite signed vertical components after orienting them from the left block to the right. The two segments need not intersect the arc only once; only endpoint separation is used. No simultaneous assignment of signs to different tracks or assumption on unsuccessful tracks is made.

## 4. A separate terminal-leaf corollary

If p in H has exactly one unit neighbor q, take X={p}, Y=H minus {p}, u=q-p. For every cross-cut diameter displacement w=y-p we have |w-u|=|y-q|<=D and |w|=D, whence w dot u>=1/2. In particular the zero-transverse case cannot be -D u. The curved cut theorem gives two distinct diameter partners of p with directions on opposite sides of its original contact ray. Thus every unit-contact leaf has diameter degree at least two, and its single unit contact ray lies strictly between two of its original diameter rays in the angular interval of width <pi centered on u. This is stronger than merely knowing that a leaf is a terminal. It applies even when the rest of H has internal diameter pairs.

## 5. Relation to the exact-triangle target

A near-unit triangle in a rhombic face of this minimum hereditary core still gives the strictly nonunit short diagonal from RHOMBUS-TRACK-DEFECTS.md. It does not by itself give a spanning cut. If a candidate angle-changing track deformation crosses only one direction of contacts, Sections 1-3 identify a rigorous obstruction: in the spanning monotone case the old diameter constraints must straddle the transverse motion, and one cannot ignore those constraints merely because some are internal to blocks. In the absence of this straddling, the explicit rotation and independent block improvements would contradict local minimality of the hereditary core, hence the original global optimizer assumption.

The near-unit matching and >n/14 packing still concern the original A; a minimum hereditary H may be much smaller, and the nonunit edges may lie in other faces. There is no proof here that a triangle-free large optimum has a nonstraddled cut, nor an unconditional diameter-shortening deformation. The root remains open. No Lean/kernel or canonical publication claim is made.
