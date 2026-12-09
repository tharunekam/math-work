# Singleton fan constraints and a stronger original defect matching

2026-12-09 UTC; w57 generation 2. Written mathematics, not Lean-verified or independently reviewed. Inputs: DEFECT-MATCHING-SIX.md and FULL-FAN-DEFECT-MATCHING.md. This is an exact geometric and graph-theoretic strengthening, not a global optimality contradiction.

Let A be an original triangle-free finite one-separated set of n>=3 planar sites. Let G be the short-edge graph at threshold 1+delta, 0<delta<=1/20, H its nonunit subgraph, f the number of actual bounded triangular G faces, and B the number of sites not incident to six distinct such faces. Set d=3n-|E(G)|. The earlier notes show degree(G)<=6, f>=2n-2d+4 and B<=6d, and every triangular face has an H-edge. At a good (full-fan) site, both the spokes and the rim contain an H-edge. The finite subset incidence bound is |F_C|<=3|C|-3 for nonempty C, with |F_C|<=4 for |C|=3, where F_C consists of faces with at least two C vertices.

## 1. Improved matching

Choose X attaining the Tutte–Berge formula, x=|X|. Let i count singleton components of H-X, v=n-x-i the total number of vertices in nonsingleton components, c the number of odd nonsingleton components, c3 the number of triples, and ce the number of even components (necessarily nonsingleton). Let a count good X vertices with no short neighbor in X. Then

    47 nu(H) >= 2n + 7f - 9B + 2a + 13c3 + 22ce
             >= 16n - 68d + 28.                         (1)

Proof. Every good singleton has an H-neighbor in X, by the spoke condition. A good X vertex has at least one rim H-edge. Both endpoints cannot be singletons of H-X, since an H-edge joining two non-X vertices puts them in the same nonsingleton component. Hence at most five of its six neighbors are singletons. If the good X vertex has no short X neighbor, both endpoints of the rim H-edge are non-X nonsingletons, so at most four neighbors are singletons. A bad X vertex has at most six neighbors. Writing B_X and B_i for the numbers of bad X vertices and bad singleton vertices respectively, the number of good singleton vertices is at most 5(x-B_X)-a+6B_X. Because B_X+B_i<=B,

    i <= 5x-a+B,   v>=n-6x+a-B.                         (2)

The slack argument of FULL-FAN-DEFECT-MATCHING applies with an additional independent saving of three for each even component: |F_C|<=3|C|-3=6 floor(|C|/2)-3. The saving of two for triples uses |F_C|<=4. Recall the exact decomposition
    6nu-f = (6x-|F_X|)+sum_C(6 floor(|C|/2)-a_C),
where F_X is the family of faces meeting X and a_C counts assigned faces outside F_X. As in the previous proof, the X-face slack and component slack attributable to F_C intersect F_X together cover at least x-B: a good X site with an X neighbor uses two face incidences of faces with >=2 X sites; a good X site without an X neighbor uses its rim H-edge in a face with exactly one X site. These charges are independent of the component-size savings because assigned faces avoid F_X and the base estimates bound all F_C. Thus

    T=6nu-f >= x-B+2c3+3ce.                             (3)

For odd nonsingleton components other than triples, the size is at least five. Even components occupy at least 2ce vertices, so c<=c3+(v-3c3-2ce)/5. Tutte–Berge gives nu=x+(v-c)/2, whence by (2)

    5nu >= 5x+2v-c3+ce
         >= 2n-7x+2a-2B-c3+ce.

From (3), -7x >= -7T-7B+14c3+21ce. Substitution proves the first inequality in (1). Inserting the earlier f and B bounds gives the second. No assumption of connectedness, selection of a contact-minimal representative, or replacement is used.

For every sequence of large ORIGINAL global optimizers with delta->0 and D*delta->infinity, the earlier disk-overlap estimate d<=7n/(D delta) therefore gives

    nu(H)/n >= 16/47 - 476/(47 D delta) + 28/(47n).

The limiting fraction 16/47=0.3404255... exceeds 20/59=0.338983... . At delta=log(D)/D every edge simultaneously excludes squared-distance rational denominators q<1/(2delta+delta^2). This is still only a necessary condition. It does not improve the fixed 8/D formal n/14 bound via this particular error estimate.

## 2. Local forced nonunit paths (independent)

Let z be a good site, with cyclic rim neighbors w_0,...,w_5. A consecutive sector whose two spokes are exact unit must have its rim edge nonunit; otherwise the sector is an exact equilateral unit triangle. If there is exactly one nonunit spoke, renumber it as zw_0. Then w_1,w_2,w_3,w_4,w_5 form a four-edge H path. In particular an H-component of size at least five meets the rim. If z has precisely two H-spokes and they are adjacent cyclically, the remaining four consecutive neighbors form a three-edge H path, forcing a component of size at least four. More generally, a cyclic gap of g sectors between successive nonunit spokes contains g-1 intermediate neighbors and a consecutive H path of g-2 edges whenever g>=2.

As a consequence, if a good site belongs to an H-component of size at most three, there must be a nearby component of size at least four or a nearby bad site. Indeed degree_H(z)=0 is impossible by the spoke condition. Degree_H(z)=1 gives the five-vertex path. If degree_H(z)=2 and the component has three sites, either those two neighbors are adjacent in H, making their triangle an actual bounded triangular G face and their spokes consecutive, or those neighbors have H-degree one. In the latter case, if either such neighbor is good, its own rim supplies the five-vertex path (at distance at most two from z, not necessarily on z's rim). Thus the unconditional formulation is: each good site of a component of size <=3 either lies within short-graph distance <=2 of a component of size >=4, or lies within short-graph distance 1 of a bad site. In particular if every H-component has size <=3, every good site is adjacent to a bad site, and n<=7B by degree<=6. So sufficiently dense original triangle-free optimizers (B=o(n)) cannot have all H-components of size <=3.

This is a local obstruction to explaining the nonunit edges purely by isolated pairs or triples, not a bound on the number of large components. It does not exclude an extensive nonunit matching or force exact unit triangles using global fixed-cardinality optimality. The remaining task is to exploit actual optimality, e.g. control the arithmetic of the original sites or produce a diameter-shortening same-cardinality exchange. No native proof or upstream submission claimed.
