# A sparse half around every balanced complete pentagon blow-up

Let G be a finite triangle-free graph with arbitrary nonnegative vertex weights of total one. Suppose there are five disjoint sets C_0,...,C_4, each of weight at least **5/26**, with every edge present between C_h and C_(h+1), cyclically. Then G has a feasible weighted half of unordered edge energy at most **1/50**. Equality holds exactly when the positive-weight support is a complete balanced blow-up of the pentagon. With uniform weights, the existence of five such sets of size at least 5n/26 gives a set of exactly floor(n/2) vertices spanning at most n²/50 edges.

More generally let c distribute mass 1/5 on each of the five sets, with an arbitrary internal probability measure μ_h, and let q be any probability weighting on the same graph. For every 0 ≤ t ≤ 1/26 the conclusion holds for (1−t)c+tq. For the displayed population criterion take t=1/26 and take μ_h proportional to the positive original weights in C_h. Then (1−t)c is coordinatewise below the original weighting. Only the positive supports of the μ_h enter the argument.

### The ten choices on the balanced core

Write Q(a,b)=Σ_uv A_uv a_u b_v with both orientations present, so the target is Q(y,y) ≤ 1/25 for y of total mass 1/2. On the balanced core there are ten minimum halves u. Each fills two nonadjacent classes and takes half of a third class. The five target-class prices under u, in ascending order, are 0, 1/10, 2/10, 3/10 and 4/10. Let i,j,k be the three least expensive labels. Among those three, only j,k are adjacent. The ten ordered pairs (i,j) are exactly the directed nonedges of the pentagon. Each u is lifted within the classes proportionally to μ_h.

For every vertex x, the set of labels h where x sees a positive-weight member of C_h is independent in the pentagon, since consecutive core classes are completely joined. Enlarge it, if necessary, to a pair N(l) of nonadjacent labels. The label l assigned to x is fixed throughout the proof. Write w_l for its q-class mass, and d_xh = 1−μ_h(N_G(x)) for h in N(l). These missing-neighbor fractions distinguish the present result from a theorem about five individual vertices. Two outside vertices assigned compatible labels can still be adjacent when their neighborhoods in a large core class are disjoint.

If a nonedge pair of classes has combined weight at least 1/2, orient its larger member as i and the other as j. Fill first i and then j from q to total 1/2. The mixed cost is at most 1/40 because i has weight at least 1/4. The endpoint q-half has ordered cost at most 1/4, simply by its total mass. The interpolated ordered cost is at most (1−t)²/25 + 2t(1−t)/40 + t²/4, strictly below 1/25 for 0<t≤1/26.

### Average cost when every nonedge pair has weight below one half

For each of the ten policies choose its half v from q by filling the i and j classes, followed by enough of k to reach half mass. Their complementary two classes form another nonedge pair, so the three chosen classes suffice. Choose proportionally within k. Write f_l for the selected fraction of q-class l in this policy and y_l=f_l w_l. The three positive y-values are w_i, w_j and 1/2−w_i−w_j.

The ideal mixed cost, using the complete pentagon label graph, equals (1−2w_i−w_j)/10. Its average over the ten policies is 1/25. Let D be the mean saving in actual mixed cost, namely the mean of Σ_x q_x f_l Σ_(h in N(l)) u_h d_xh. Thus the true mean mixed cost is 1/25−D.

The ideal ordered q-half cost is 2w_j(1/2−w_i−w_j). With z_l=w_l−1/5, its mean is exactly

    1/25 − (1/5) Σ_{unordered pentagon nonedges {a,b}} (z_a+z_b)².

In particular the mean is at most 1/25, with equality only at balanced label masses, since the nonedge graph is an odd cycle.

For a true edge xy missing from the pentagon label graph, the assigned labels have a common neighbor h, including the case of equal labels. Triangle-freeness forces the actual neighborhoods of x and y inside C_h to be disjoint. Hence d_xh+d_yh≥1. Charging both endpoints and using Σv_x=1/2, the actual ordered q-half cost is at most its ideal cost plus Σ_x q_x f_l Σ_(h in N(l)) d_xh.

Fix a class l and a neighbor h of l. Across the ten policies, l is full four times and partial twice. Over the four full occurrences the total selected core mass on h is 1/10. On the two partial occurrences its values are 1/5 and zero. If the respective fractions of l selected in those two policies are r and s, the ten-term charge coefficient is 4+r+s while the ten-term mixed saving coefficient is 1/10+r/5. For 0≤r,s≤1,

    4+r+s ≤ 50(1/10+r/5).

Summing gives mean actual ordered q-half cost at most 1/25+50D. Interpolating each physical half as (1−t)u+tv preserves its vertex capacities and total 1/2. Its average ordered cost is at most 1/25 + t(52t−2)D. This proves the claim for t≤1/26.

### Equality and ordinary vertex sets

For t>0, unbalanced label masses yield a strictly negative square term. At balanced class masses r=s=1/2 for every partial occurrence, so the defect-charge ratio is only 25. Any positive missing-neighbor fraction on a positive q-vertex makes the average strict throughout the stated interval. Otherwise all nominal class neighbors are completely seen on the positive core supports, and triangle-freeness prohibits all extra edges on the positive support. Each label has original weight exactly 1/5. A missing positive edge between consecutive classes makes at least one of the ten true costs strictly smaller, since one of the policies uses both endpoint classes with positive fractions. The complete balanced pentagon blow-up attains equality: its minimum reduces to five class coordinates. Moving mass between two partial coordinates until one is at capacity or zero never increases the minimum, because along that line the quadratic is concave. The endpoint has two full coordinates and one half coordinate, and direct enumeration gives ordered minimum 1/25. At t=0 the graph on positive support already has this form.

For uniform weights the same two-coordinate rounding argument in the original graph leaves at most one fractional vertex. For odd n discard the last half-vertex to retain exactly floor(n/2). This does not increase edge count.

The [finite arithmetic checker](verify-balanced-pentagon-core.mjs) reconstructs the ten policies, the price on each class, all ten directed label-neighbor charges, the degree-two identity on the zero-sum weight hyperplane by exact polarization, and the balanced pentagon endpoint minimum.
