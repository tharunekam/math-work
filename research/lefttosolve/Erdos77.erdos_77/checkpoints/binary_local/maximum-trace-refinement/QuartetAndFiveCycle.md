# The exact five-vertex exponent and the quartet budget

For a red/blue template T, normalize A=B=1 and put x_i=a_i b_i as in BoundedTemplateClosure.md. Here the weights may be arbitrary nonnegative reals.

Every four vertices obey Σx_i≤1. A non-bipartite graph on four vertices contains a triangle: any odd cycle has length three. Two triangles of different colours on these vertices would share an edge, which is impossible. Choose a bipartite colour, say red. On one red bipartition class assign intervals [0,a_i) and on the other assign (1−a_i,1]. Endpoints are irrelevant to the real integral. Intervals of red-adjacent vertices have disjoint interiors by the red edge budget. For almost every point the labels covering it therefore form a blue clique, whose b_i sum is at most one. Integration gives Σa_i b_i≤1. If blue was bipartite exchange the coordinates. For integer weights the proof uses exactly A slots with opposite half-open intervals, so no boundary terms enter.

Suppose t≥4. Sort x_1≥⋯≥x_t≥0. The preceding conclusion bounds the first four entries in total by one. For j=1,…,t let v_j be the vector with its first j entries equal to 1/min(j,4), its other entries zero, and set x_{t+1}=0. The coefficients λ_j=min(j,4)(x_j−x_{j+1}) are nonnegative; their sum is exactly x_1+⋯+x_4≤1. They give x=Σ_j λ_j v_j entry by entry. Include the zero vector with the remaining coefficient. For every real p≥1 the convex function Σ x_i^p is at most the largest value at these vertices. Its value at v_j is j/min(j,4)^p, giving

      Σ_i x_i^p ≤ max(1,t/4^p).

In particular all graphs of order at most 4^p have the p-budget. For t<4 the same integral proof gives the linear budget, and all larger exponents follow from x_i≤1. At t=5 the unit-weight red cycle C₅ and its blue complementary cycle have normalized areas 1/4, so the left side equals 5/4^p. This proves the exact universal real exponent P(5)=log(5)/log(4) with no restriction on template weights. It also proves P(t)=1 for 1≤t≤4 under the convention P≥1.

The companion Lean sources give an integer proof independent of real convexity. Among any four largest entries a,b,c,d let s be the smallest. The non-pure monomials in the multinomial expansion give

      (a+b+c+d)^p ≥ a^p+b^p+c^p+d^p+(4^p−4)s^p.

RamseyQuartetBudget.lean proves this by binary grouping and monotonicity, then selects the four largest entries of an arbitrary finite set. RamseyBipartiteBudget.lean uses the actual slot count, a finite four-vertex two-colour table evaluated by Lean, and literal clique sets. RamseyGraphTemplate.lean restricts the clique capacities along an arbitrary injection and applies both conclusions to an actual graph. Their native verdict, exact sources and approved-axiom audits are tracked by the dedicated workflow. The real exponent formula in this note is an ordinary mathematical argument; none of the sources claims the open diagonal Ramsey limit.
