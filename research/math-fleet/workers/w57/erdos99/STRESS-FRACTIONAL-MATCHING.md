# Vertex stress capacity and rounding to disjoint original contacts

Written mathematical continuation of STRESS-PROJECTION-TRANSPORT.md (commit 317ef0ae7daaf672e942cedbd63d88310e99aa79). No Lean claim. For any nonnegative normalized vertexwise equilibrium stress (alpha on original unit edges, beta on original diameter pairs), the projected cut equation holds as proved there. D is the original diameter.

## Uniform star capacity

Fix an original site p and unit projection direction v. Put s_x=v dot x and c_e=|v dot u_e|. Choose generic cuts at s_p-epsilon and s_p+epsilon with epsilon positive smaller than the absolute nonzero projected differences from s_p to all other sites. Every incident unit edge with c_e>0 crosses exactly one of these two cuts. Its contribution to the sum of the two nonnegative left sides of the cut equation is alpha_e*c_e. Other edges contribute nonnegatively. The sum of the right sides is at most 2/D times sum_F beta_f*c_f. Thus for each v,

    sum_{e incident p} alpha_e*c_e <= (2/D) sum_F beta_f*c_f.

Averaging v on the unit circle, and dividing by the positive mean 2/pi of absolute cosine, gives

    sum_{e incident p} alpha_e <= 2/D.              (7)

No degree hypothesis or exclusion of boundary sites is required; projected coincidences give zero contributions. It is important to use two cuts, not a single cut through the vertex.

Consequently x_e=(D/2)*alpha_e is a feasible fractional matching in the original unit-contact graph, and its total weight is D/2. On any contact subgraph H, restrict these weights: they remain feasible and have total (D/2) times the stress mass of H. In particular every vertex cover of H has size at least this quantity.

## Triangle-free rounding

For completeness, a finite triangle-free graph with a fractional matching of total W has an ordinary matching of size at least 4W/5. Optimize the sum of edge variables under the nonnegative degree-at-most-one constraints, and take an extreme optimum. Remove zero variables and edges of weight one (the latter have no other positive incident edges). On the remaining fractional-support graph, let m be its number of edges and t the number of tight vertex degree constraints, componentwise. If m>t, the incidence matrix on tight vertices has a nonzero kernel; sufficiently small positive and negative perturbations in that kernel preserve every strict inequality, contradicting extremality. Every tight vertex has at least two incident fractional edges, and every other support vertex has at least one. Counting incidences gives 2m>=2t plus the number of nontight support vertices, so there are no nontight vertices and m=t. Every vertex has degree exactly two. Each component is a cycle; an even cycle would again admit a nonzero alternating perturbation, while the tight equations on an odd cycle force all weights to 1/2. Because the graph has no triangle, an odd cycle has length k>=5. Selecting floor(k/2) disjoint edges retains a fraction (k-1)/k>=4/5 of its fractional weight. Keeping each integral edge and rounding independently proves the bound. This argument does not require the graph to be planar.

In a triangle-free original optimizer the unit-contact graph is triangle-free. Hence it has an original unit-edge matching of cardinality at least 2D/5. More generally, in H the same reasoning gives

    matching(H) >= (2D/5) sum_{e in H} alpha_e.

Use H consisting of unit edges whose midpoints lie strictly outside ANY radius-D/4 disk. The projected transport lemma gives stress mass >=1-2/pi-4/(pi D)>7/20 for D>=160. Thus

    matching(H) > 7D/50.

This improves the edge-greedy bound 7D/180 in the earlier projection note and gives a disjoint original contact family of linear size outside every such disk. More generally for arbitrary radius r with 4(2r+1)<pi D, the same estimate gives matching(H)>= (2D/5)*(1-4(2r+1)/(pi D)). The weight restriction can be used on tied contact graphs of second-order deformations.

## Scope and next obligation

The proof uses true original optimality through a normalized vertexwise stress (or assumes such a stress directly). All edges in the matching have length EXACTLY ONE; these are not the almost-unit nonunit edges of the arithmetic matching. This is a linear D bound, whereas n is of order D^2. A ring-like stress support can still satisfy this result and leave most bulk sites unstressed. The missing theorem would relate the abundant nonunit near-edge matching to a forbidden concentration or deficient cut of EVERY possible normalized vertexwise stress, or exhibit a nonlocal competitor. No root proof or official proof submission is claimed.
