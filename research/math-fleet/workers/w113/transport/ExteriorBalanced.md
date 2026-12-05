# An exterior-weight neighborhood with arbitrary pentagon weights

Let the eight exterior weights first all be b=(1−P)/8, where P is total pentagon mass and 0≤P≤1/2. The five pentagon weights are arbitrary nonnegative numbers. There is a half of ordered edge energy at most 1/25−1/5625. This conclusion holds without the independence, density, symmetry, or strict positivity assumptions in the registered problem.

## A pentagon estimate

Write a_i for the pentagon masses in registered index order. The independent pairs are consecutive cyclic indices. Let M=max_i(a_i+a_{i+1}), so M≥2P/5 by summing the five pairs. We can select total mass P/2 on the pentagon. If M≥P/2, take this mass inside a maximizing independent pair, for zero pentagon energy. Otherwise rotate its indices to 0 and 1 and put r=P/2−M. The remaining masses a_2 and a_4 are each at least P−2M=2r. Indeed, a_2+a_3≤M gives the lower bound on a_4, and a_3+a_4≤M gives the lower bound on a_2. Vertex 2 sees only 0 in the maximizing pair, and vertex 4 sees only 1. Fill the pair fully and place r on whichever of 2 and 4 sees the smaller pair weight. This costs 2r min(a_0,a_1)≤M(P/2−M). On [2P/5,P/2] the function x(P/2−x) is decreasing, so the cost is at most P²/25.

## A half on the thirteen vertices

Take the pentagon selection above and fill the exterior independent set {t0,t2,t4,t7} with b at each vertex. These contribute (1−P)/2. Each pentagon vertex sees exactly one of the four selected exterior vertices; the ordered cross term is bP. Consequently Q≤P(1−P)/8+P²/25. For 0≤P≤9/20 this expression is increasing and is at most 3123/80000 at P=9/20.

For 9/20≤P≤1/2, first consider either of the pentagon pairs {p0,p1} and {p2,p3} with mass m≥9/50. If one exists, take it in full, put u=(1/2−m)/6 at each of the six exterior vertices nonadjacent to it, and take zero elsewhere. Here 0≤u≤4/75≤1/16≤b. Both six-vertex supports induce exactly seven undirected exterior edges. Thus the ordered energy is 14u²≤224/5625=1/25−1/5625.

It remains to handle the case where both pair masses are below 9/50. The three other pentagon pairs have total mass at least 2P−9/25. Hence M≥L=(2P−9/25)/3≥2P/5. When M≥P/2, the independent-pair construction has ordered energy bP≤1/32. Otherwise the monotonicity estimate strengthens the pentagon contribution to L(P/2−L). The full energy is at most

$$
P(1-P)/8+L(P/2-L)=13329/340000-(17/72)(P-81/170)^2.
$$

Its gap below 1/25 is at least 271/340000, larger than 1/5625. This proves the uniform margin.

## Arbitrary exterior weights near this family

For any other unit distribution v with the same pentagon weights, put b=(1−P)/8 and set
$$
d=\tfrac12\sum_{j=0}^7|v(t_j)-b|.
$$
This is exactly the total variation distance to the equal-exterior distribution. The verified half-witness transport bound gives a half at v of energy at most 1/25−1/5625+d. Thus d≤1/5625 suffices on the entire five-dimensional family of pentagon weights. The same conclusion holds for any admissible v within total variation 1/5625 of any center in this family. The full four-region problem remains open. The companion exact replay checks the finite adjacency assertions and the polynomial identity. The kernel audit of the transport lemma is in the W113 checks directory; the present general pentagon argument is a mathematical proof.
