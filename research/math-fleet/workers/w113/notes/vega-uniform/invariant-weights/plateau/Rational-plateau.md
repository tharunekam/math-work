# The exact first change of minimizing policy on the invariant line

For the four vertex orbits of the original Vega graph, in the order represented by vertices 0, 1, 4 and 5, take per-vertex weights

    w(t) = (t/10, (1−t)/10, 1/10, 1/8).

Write `m(t)` for the least unordered edge weight of a real half of this weighting. For every real `t` from zero to one tenth the following formula holds.

    1600 m(t) = min(30, 34 − 40t − 16t²).

The two polynomials coincide at exactly one point of this interval, namely `θ=(√29−5)/4`. Thus every real half costs at least 3/160 up to and including θ. Immediately to the right the minimum falls below 3/160. The computation below uses integer arithmetic throughout. Only the last identification of θ uses a square root.

## Reducing a real half to a policy

In a box sliced by a single fixed-sum constraint, vary two fractional coordinates by opposite amounts. The edge-weight objective is concave in this displacement because the quadratic term is minus the product of the step squared and the adjacency indicator. One of the two endpoints has no greater cost, and at least one of the two coordinates then meets a bound. Iteration gives a half with at most one fractional coordinate and no greater cost. Zero-capacity coordinates cause no difficulty. An all-boundary half is also represented by a pivot at one of its boundaries. Consequently the least cost is the minimum over the 13 choices of pivot and the 4,096 choices of full mask avoiding that pivot.

Multiply every coordinate by 40. The four capacities become `4t, 4−4t, 4, 5`, and a half has mass 20. At a policy, all full vertices take their full capacities. The pivot takes the residual after subtracting the full mass from 20. Feasibility means that this residual and the remaining pivot capacity are nonnegative. Both are affine in `t`. Its unordered edge cost, multiplied by 1600 and diminished by 30, is an integer quadratic `f(t)=a+bt+ct²` obtained by summing one product over each of the 28 original edges.

## Integer verification on the whole interval

Write `y=240t`. Four integer points, `0,15,20,24`, suffice for every change of feasibility on the interval. At every one of the four points the checker tests each policy directly. On each of the three open intervals it tests whether a feasibility inequality is strictly violated throughout. An affine expression has this property if it is nonpositive at both endpoints and strictly negative at one. Every remaining open interval is feasible at both endpoints, as the checker verifies.

For endpoints `l,h` in these integer coordinates, define

    B(l,h) = 2·240²a + 240(l+h)b + 2lhc.

The three nonnegative quantities `B(l,l), B(l,h), B(h,h)` certify `f≥0` on the closed interval. Indeed for `y=(1−u)l+uh`, twice the scaled value is the sum of these three controls with coefficients `(1−u)², 2u(1−u), u²`. The same identity covers a single point.

Among all 53,248 physical policies, exactly 10,816 are feasible somewhere in the interval. For 10,800, these controls are nonnegative even on their entire feasible interval at once. The other 16 all have exactly the same gap polynomial `4−40t−16t²` and are feasible throughout. Twelve policies have zero gap identically, including full mask 368 with pivot 9. One exceptional policy uses full mask 3417 with pivot 1. Both witnesses give actual original real halves, establishing the stated minimum.

Across all 159,744 open policy intervals the checker rejects 129,370 by a strict feasibility inequality, accepts 30,358 by three rational Bernstein controls, and recognizes the single exceptional quadratic in the remaining 16. It also tests all 212,992 point incidences. The full mask and pivot lists, per-pivot counts, and seven exact rational domains are in `rational-census.json`. This arithmetic proof is independent of the earlier 65,292 signed comparisons over the full line. The Lean proof of the finite integer calculation is separate.
