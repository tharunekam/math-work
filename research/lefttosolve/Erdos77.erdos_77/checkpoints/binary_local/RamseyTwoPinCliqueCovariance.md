# Opposite-colored clique counts under two vertex pins

Let F be the family of red K_r's and H the family of blue K_s's of an actual finite two-edge-colored graph on N vertices, with r,s≥2. Write f=|F|, h=|H|. Give the vertices independent binary colors. Let X and Y count the respective cliques that become monochromatic in their *vertex* colors, allowing either common vertex color. Opposite edge-color cliques can meet in at most one vertex, since two common vertices would give an edge both colors.

At fair vertex probabilities, any S∈F and T∈H have independent monochromaticity indicators. Disjoint cliques depend on disjoint random variables. If they share v, condition on its color: each of the two conditional probabilities is constant across that choice. Thus E[XY]=E[X]E[Y] with E[X]=2^(1−r)f, E[Y]=2^(1−s)h. RamseyCliqueIndependence.lean and RamseyCliqueFamily.lean give kernel-checked finite counts with these powers of two cleared.

For arbitrary independent vertex probabilities p_i, put q_i=1−p_i. The covariance contribution of S,T is zero when disjoint. When S∩T={v}, condition on v again. The contribution is exactly

    p_v q_v · [∏_{u∈S\{v}}p_u − ∏_{u∈S\{v}}q_u]
              · [∏_{w∈T\{v}}p_w − ∏_{w∈T\{v}}q_w].

Products correspond to the two conditional probabilities for each clique. Summing this exact formula gives the covariance of the counts. In particular at constant p the covariance is J p(1−p)[p^(r−1)−(1−p)^(r−1)][p^(s−1)−(1−p)^(s−1)], where J is the number of intersecting pairs (S,T).

## The local inequality

Define d_F(u,w) to be the number of red r-cliques containing the distinct vertices u,w; set its diagonal values to zero. Define d_H in the same way. For u≠w put

    M_uw = Σ_v [d_F(v,u)d_H(v,w)+d_F(v,w)d_H(v,u)].

A nonzero term counts a singly intersecting pair of cliques with v in common and u,w in opposite exclusive parts. An opposite pair cannot also contain u or w in common. Fix vertex color 1 at u, vertex color 0 at w, and retain independent fair colors elsewhere. In the preceding covariance formula, the only nonzero terms are precisely these pairs. Their individual contributions are −2^(2−r−s). For a single red clique, the marginal probability of being monochromatic is 2^(1−r) unless it contains both u,w, when it vanishes. The corresponding blue statement has s in place of r. Hence exactly

    EX  = 2^(1−r) [f−d_F(u,w)],
    EY  = 2^(1−s) [h−d_H(u,w)],
    Cov(X,Y) = −2^(2−r−s) M_uw.

Pinning the same color at both u,w instead changes all three minus signs to plus signs. This can produce strictly negative as well as strictly positive covariance for the same graph through the choice of pins.

Suppose X≥1 and Y≥1 for every binary vertex coloring. These are independent vertex-Ramsey covering conditions, satisfied for the respective clique ranks at a maximum avoider of (2r−1,2s−1) under the previously proved partition criterion. Write A=f−2^(r−1), B=h−2^(s−1). The two pinned means imply A≥d_F(u,w) and B≥d_H(u,w). Positivity of E[(X−1)(Y−1)] under the opposite pins yields the stronger *pointwise* restriction

    (A−d_F(u,w))(B−d_H(u,w)) ≥ M_uw.

There is no factor 2^(−N) in this bound. Sum over unordered distinct u,w. The product d_F(u,w)d_H(u,w) is zero since the edge uw has only one color. The sum of red codegrees is choose(r,2) f and similarly for blue. Each intersecting (S,T) contributes (r−1)(s−1) times to the sum of M_uw, once for each choice in the two exclusive parts. Thus

    (r−1)(s−1)J + B choose(r,2)f + A choose(s,2)h ≤ choose(N,2) A B.

Also J=Σ_v d_F(v)d_H(v), with the one-vertex degrees defined by clique incidence. `RamseyPinnedCodegrees.lean` verifies the pointwise opposite-pin inequality and its exact mixed codegree sum. `RamseyTwoPinBound.lean` verifies the two single-family masses and their joint obstruction, with all powers of two cleared. The summed inequality, same-color pin formula, and general probabilities are derived above. These finite results leave the diagonal Ramsey-root limit open.

## Exact finite calibration

The accompanying program enumerates every vertex assignment for each pair of pinned vertices of the 5-cycle and the 13-vertex circulant with red differences ±1,±5. It checks both same and opposite pins, including the means, signed covariance, every pointwise inequality, and the summed identity. On the 5-cycle all ten unordered pairs have M=2 and pointwise slack 4; the summed comparison is 50≤90. On the 13-vertex graph there are 26 red edges, 78 blue triangles, and J=936. The three types of vertex pairs have respectively M=28,26,18 and pointwise slacks 1674,1654,1638. Its summed comparison is 9412≤138528. The visible slack quantifies what these constraints leave unresolved even in small genuine colorings.
