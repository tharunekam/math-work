# What the remaining convex-layer inverse problem must use

Let R(A) be the number of rare lengths and D(A) the number of distinct lengths. If R(A) stays bounded along a sequence of n-point sets, pair counting gives D(A)≤n/2+O(1). The positive-density line and circle results in this lane exclude a line or circle containing a positive fraction of the points. If any real algebraic plane curve of bounded degree contains a positive fraction, choose an irreducible component containing a positive fraction (the number of components is bounded by the degree). If this component is neither a line nor a circle, the Pach–de Zeeuw theorem gives Ω_d(n^(4/3)) lengths, contradicting the pair budget. Thus every fixed-degree algebraic curve must have o(n) points as well. The implied thresholds are not uniform as degree grows.

Source: J. Pach and F. de Zeeuw, *Distinct distances on algebraic curves in the plane*, Combinatorics, Probability and Computing 26, https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/distinct-distances-on-algebraic-curves-in-the-plane/0C7AC997A40A263E521284A61804CE46 .

## A diameter graph obstruction

For arbitrarily large odd n there exist strictly convex n-point sets in which the diameter is attained n times and no four vertices are concyclic. This example illustrates why a convex inverse argument for Erdős 132 needs the global distance spectrum.

Start at a regular odd n-gon, n≥5, and follow the n diametral chords as a single star cycle, visiting vertices in steps of (n−1)/2. Fix the lengths of these n chords. At the regular configuration their squared-length constraint Jacobian has full row rank: a linear relation among its rows gives force balance at each vertex along two nonparallel incident vectors, hence both coefficients vanish. The equations describe a real-analytic manifold in a neighborhood by the implicit function theorem. Strict convexity and strict domination of every nonstar chord by the common star length persist on an open neighborhood.

For each four-element set of vertices choose a member p having a cycle neighbor q outside the four. This is possible as the cycle is connected and the four do not exhaust it. Let a,p,q,b be those four consecutive star-cycle vertices. Freeze all vertices other than p,q. Move p on a small arc of its fixed-radius circle about a. The two fixed-radius circles for q, centered at p and b, intersect transversally at the original q, so q can be varied analytically with p to preserve both lengths. The other three vertices of the tested four-element set remain fixed, on the original circumcircle. The circle centered at a is different from that circumcircle, whose center is the polygon center, so this small arc moves p off the latter circle. The incircle determinant of the selected four is therefore nonidentically zero on the local analytic manifold. Taking a connected local chart, each of the finitely many such determinants has a zero set with empty interior. A point outside their union retains all star edges as diameters and has no four vertices concyclic. The construction is a barrier only; it does not preserve the regular polygon's small total distance count.

## Current scope of the published convex results

Fishburn's classification treats equality in the convex minimum floor(n/2). Proposition 1 of his 1995 paper introduces a threshold for excess distances forcing containment in a regular polygon and gives only limited cases; unboundedness of this threshold is conjectural there. The convex equality theorem does not apply to a positive-density hull layer with a merely linear bound on its distinct distances. https://doi.org/10.1016/0925-7721(94)00020-V

The Nivasch–Pach–Pinchasi–Zerbib result gives a convex vertex with roughly (13/36)n pinned distances. This does not yield D(A)>n/2 for an arbitrary positive-density convex subset. https://arxiv.org/abs/1207.1266

The bisector-energy structural alternatives of Lund–Sheffer–de Zeeuw are stated for O(n/sqrt(log n)) distances and include a sublinear-rich-subset alternative. They supply neither the needed linear point concentration nor the required n/2+O(1) hypothesis. https://doi.org/10.4230/LIPIcs.SOCG.2015.537

Clemen, Dumitrescu and Liu prove the first Erdős–Pach assertion for a wholly convex set and for their first-two-layers smallness condition. They do not prove unrestricted divergence. https://doi.org/10.1007/s10474-025-01562-y

No verified inverse theorem was identified that converts a positive fraction of vertices in convex position and D(A)≤n/2+O(1) into positive-density concentration on a line, circle or fixed-degree curve. The unrestricted question remains open in this work.
