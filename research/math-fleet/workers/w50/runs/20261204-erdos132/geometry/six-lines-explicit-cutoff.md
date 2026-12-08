# Explicit bound of 95,925 sites on six concurrent lines

Every finite planar configuration on at most six concurrent lines with at least 95,926 sites has two rare distances. This bound is independent of the angles and the radial coordinates. Combined with the decagonal, 24-ray field, and mixed-grid reductions it gives the following **finite cutoff for the full rational-squared-radius torsion-direction family**: any counterexample in that family has at most 95,925 sites. This conclusion does not give a finite enumeration of their coordinates.

## Two rich nonorthogonal lines

Let n≥90,000 and assume at most one rare distance. Then the number d of distinct positive distances satisfies 2d≤n. Collinear configurations are already settled. Ignore the common intersection if it is a site, leaving at least n−1 points, and take the richest line with b noncentral sites. The collinear-slope bound gives 32b≤11n+1132, hence

    (33/200)n ≤ b ≤ (69/200)n.

The lower bound follows from b≥(n−1)/6. Discard this line and its perpendicular if present. If there is no perpendicular and five other lines remain, discard any one of those five. At most two lines each of size b have been discarded. Some remaining line, nonparallel and nonorthogonal to the first, contains c≥(n−1−2b)/4 sites, and c≤b. In particular c≥n/14 and b≤c². The product satisfies bc≥n²/38: the lower bound b(n−1−2b)/4 is concave in b and its two endpoint values at (33/200)n and (69/200)n exceed n²/38 for n≥90,000.

## Explicit distinct-distance incidence estimate

Use signed line coordinates a and t, so squared cross distances are a²+t²−2γat, with γ the cosine of the angle and 0<|γ|<1. Let E count ordered equalities between two cross edges. Cauchy–Schwarz gives d≥(bc)²/E. Terms with a'=±a contribute at most 4bc: choose a,t and the sign, and solve a quadratic for t'. The analogous t'=±t terms cost at most 4bc.

For the remaining equalities use the at most b² points (a,a') with a'≠±a, and the at most c² hyperbolas indexed by t'≠±t:

    (X−γt)²−(Y−γt')² = (1−γ²)(t'²−t²).

There are two smooth branches. Distinct parameter pairs give distinct equations because the linear coefficients determine t,t'. Two curves intersect at most twice: subtraction gives a nonzero affine linear equation and a nondegenerate hyperbola contains no line. By the same argument with the variables and parameters exchanged, at most two parameter curves contain two distinct points from the point set. The exclusions a'≠±a ensure the corresponding dual hyperbolas are nondegenerate.

Join consecutive incident points along each branch. If I counts incidences, the drawing has at least I−2c² edges before discarding parallel edges. The multiplicity of any pair is at most two. Keep one edge for each pair to obtain a simple graph with V≤b² vertices and e≥(I−2c²)/2 edges. Its drawing has at most 2 binom(c²,2)≤c⁴ crossings counted by curve pairs; coincident crossings can be perturbed locally without exceeding that bound. For e≥4V the elementary crossing lemma gives e³≤64V² cr, hence e≤4(bc)^{4/3}. One proof of the constant samples vertices with probability 4V/e in a crossing-minimal simple drawing, and applies Euler's edge bound after deleting an edge at each crossing. Otherwise e<4b²≤4(bc)^{4/3} by b≤c². Thus

    E ≤ 8(bc)^{4/3} + 2c² + 8bc.

This is the two-line hyperbola construction of Sharir, Sheffer and Solymosi, with constants kept explicit and signed coordinates retained. [Published construction](https://arxiv.org/abs/1302.3081).

Using b,c≤7n/20, the final two terms are at most 5n²/4. For n≥90,000 this is at most (bc)^{4/3}/10, since bc≥n²/38 and (90,000)² ≥ (25/2)³ 38⁴. We have

    n/2 ≥ d ≥ (bc)^{2/3}/(81/10) ≥ (n²/38)^{2/3}/(81/10).

Cubing yields n≤38²(81/20)³=767400804/8000=95,925.1005. Thus n≤95,925, and the same conclusion for a possible counterexample is automatic for n<90,000.

The collinear-slope estimate uses the classical small-difference-set inverse theorem and a strictly convex one-dimensional distance function. The proof above is ordinary mathematics, distinct from a full formalization of the incidence theorem. It covers every six-line direction system, including the unbounded-size Eisenstein row left by mixed-grid-finite-bound.md.
