# Distances among diameter endpoints

Let a finite planar set have diameter D. Let B consist of the endpoints of its diameter edges and m=|B|. Every site of B still has a diametral mate in B. For every 0<d<D, the d-graph on B has maximum degree two. The diameter itself has at most m unordered edges by the planar diameter bound. Consequently every distance of B is rare in B, and |B|−1 ≤ 2|rareDistances(B)|.

Fix a diameter a,z and use its direction as the positive horizontal axis, with a at the origin. Every other site has strictly positive horizontal coordinate, by polarization with the two closed diameter disks. If b is a subdiameter neighbor of a and b′ is its diametral mate, b′ cannot be a. If b′=z then b′ has zero height and b is off the base line. Otherwise the disjoint diameters az and bb′ have their other endpoints strictly on opposite sides of the base line. Take positive-height b,c with equal distance from a and x_b<x_c. Equal radii give y_b>y_c. For the mate c′, we have x_c′>0 and y_c′≤0, so

    |b−c′|²−|c−c′|² = 2(x_c−x_b)x_c′ + 2(y_c−y_b)y_c′ > 0.

This contradicts that cc′ is a diameter. With x_b=x_c the two positive heights coincide immediately. Reflecting the vertical coordinate covers the negative-height side. There is therefore at most one such neighbor on each half-plane.

A related monotone chain on a diameter 13-cycle appears in Alon Amit and Claude (Anthropic), *The largest planar seven-distance sets*, version 2, §5.3, Lemma 11, Step 2. Their Lemma 8(2) gives the strict crossing criterion for disjoint diameters. The coordinate argument here applies to general finite families of diameter endpoints. Source: https://hexagonmath.org/2610.00534v2

## One extra site

Suppose A=B∪{x}, with x outside B, and let R be the canonical rare count of A. For each positive distance d let t_d count B sites at distance d from x. Write K for the number of distances in B and P for the number of popular distances in A. A distance realized only by edges from x has multiplicity ≤m, so each popular distance is realized in B and P≥K−R. We have 2K≥m−1.

At any popular d the total multiplicity is at least m+2 and the internal multiplicity is at most m, so t_d≥2. Since all the t_d sum to m, at most m−2P≤2R+1 popular distances satisfy t_d≥3. Every other popular distance has exactly two spokes and exactly m internal edges. It differs from D because D is rare in A. Its internal graph has maximum degree two and degree sum 2m; hence every site has degree exactly two.

Excluding the diameter and all those two-regular classes leaves at most 3R+1 internal distance labels. Each has degree 0, 1 or 2 at each endpoint. The corresponding degree vector determines the diameter degree by subtraction from m−1, and hence determines the full sum of squared distances from the site to B. The identity

    Σ_{y∈B} |p−y|² = m|p−o|² + Σ_{y∈B}|y−o|²,

where o is the centroid of B, shows that B lies on at most L=3^(3R+1) concentric circles. If the one extra site x is the centroid, every two-regular popular length has two spokes, and must be the radius of one of these L circles. Therefore K≤L+3R+1 and

    m−1 ≤ 2·(3^(3R+1)+3R+1).

The two Lean modules prove the endpoint result and the matching specialization. This one-extra-site counting and centroid consequence is a mathematical derivation, pending a separate formalization.
