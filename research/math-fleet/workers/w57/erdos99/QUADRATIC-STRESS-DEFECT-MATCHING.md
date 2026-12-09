# Quadratic stress defect matching for coherent finite missing components

2026-12-09 UTC, w57 generation 3, run w57-erdos99-20261205. Written mathematics only, not independently reviewed or Lean-verified. Uses FINITE-MISSING-COMPONENT-EXCHANGE.md and the positive equilibrium stress of TWO-VACANCY-CLUSTER-RIGIDITY.md. Unlike the five-, six- and seven-vacancy rigidity results, there is no bound on vacancy cluster size and no exclusion of the six-ring.

## Statement

Let A be an original one-separated n-site global diameter minimizer, D>1, and Lambda an exact unit triangular lattice phase. B=A intersect Lambda. Choose any collection of finite missing components C of Lambda minus B. Suppose each assigned original off-lattice population A_C can be rounded to sites of C with displacement at most epsilon, 0<epsilon<1/2, and the unassigned vacancies in C are independent (no two at lattice distance one). Let m=sum |A_C|, f=sum (|C|-|A_C|), and tau the original diameter-graph minimum vertex-cover number. If A is triangle-free then for every delta>0, there is an original matching of t nonunit edges of squared lengths in (1,1+delta) satisfying

    10 t >= 2 m - 6 f - 36 m epsilon^2/delta.                 (1)

Moreover f<=tau-1 by genuine global optimality. In particular for delta=72 epsilon^2,

    20 t >= 3 m - 12 f >= 3 m - 12(tau-1).                   (2)

If m>6(tau-1), an original exact triangle must exist whenever all squared distances of original pairs with occupied unit lattice labels in these components are rational of reduced denominator at most 1/(36 epsilon^2). (For the meaningful case epsilon>0.) At epsilon=O(1/D), this is a quadratic rather than a linear denominator scale, conditional on the coherent-component hypothesis. No assumption that all n sites are near one phase.

## Proof: finite-support stress and quadratic energy

Rounding is injective by one-separation and 2 epsilon<1; every rounded label lies in C by blocker locality. Let S be the union of rounded labels (size m), F the union of the unassigned vacancies (size f). Distinct components have no adjacent vertices, so F is independent even across components. Define u_x on Lambda minus F to be the displacement to the corresponding original off-lattice site for x in S, and zero elsewhere. Every edge of the occupied unit lattice graph touching S has endpoints corresponding to original sites: the other label in the same missing component is rounded if occupied, and a neighboring label outside that component must belong to B. Thus all occupied unit edges have nonnegative squared gap g_xy=|y+u_y-x-u_x|^2-1, whether or not their endpoints correspond to original sites. The auxiliary configuration is finite-support, not a new original optimizer. Only the nonnegative gaps on edges are needed.

Set w_xy=1 plus the number of vacant six-neighbor rings containing the occupied edge xy. Every such ring is occupied since F is independent. At an occupied x, put k_x=number of vacant unit neighbors. The two extra incident ring directions associated to each vacant neighbor v sum to v-x. Therefore sum_y w_xy(y-x)=0 by the complete six-direction equilibrium. The weighted degree is (6-k_x)+2k_x=6+k_x<=9 because independent vacancies occupy an independent subset of the six-cycle of neighbors. Each w_xy is positive. All nonzero edge sums are finite. Expanding the squared gap and summing over unordered occupied edges gives the exact identity

    sum_e w_e g_e = sum_e w_e |u_y-u_x|^2,

since the linear term cancels by equilibrium. By |a-b|^2<=2(|a|^2+|b|^2) and the weighted-degree bound,

    sum_e g_e <= sum_e w_e g_e <= 2 sum_x (6+k_x)|u_x|^2
                <= 18 m epsilon^2.                         (3)

This controls the TOTAL original squared gap of these label-neighbor edges quadratically in positional error even for arbitrarily large independent vacancy clusters. The elementary pointwise bound alone is linear in epsilon. In particular at most 18m epsilon^2/delta edges can have gap >=delta. Edges of positive gap all touch S, hence represent original pairs.

## Proof: face count and matching

There are at least 2m distinct elementary lattice triangles touching S, by counting 6 incidences per moved label and at most 3 per face. At most 6f of these contain a vacancy. Every remaining face has three original sites (any occupied neighbor of a label in S corresponds to an original site). Its three occupied edges have nonnegative gaps; at least one is strictly positive by original triangle-freeness. At most 2(18m epsilon^2/delta) faces can contain an edge with gap >=delta, since each occupied edge belongs to only two elementary faces. Thus at least 2m-6f-36m epsilon^2/delta distinct original faces have a positive gap strictly below delta.

Take a maximal matching of edges with gap in (0,delta) in the occupied label graph. Every such edge touches S; the matching maps injectively to disjoint original pairs because the rounded labels and B give distinct original sites. The endpoints of the matching cover all these fine edges. Each matched edge has two adjacent lattice endpoints; their incident elementary face stars have union size 6+6-2=10. Hence at most 10t distinct faces touch the endpoints of the matching. All the fine faces just counted must touch those endpoints. This proves (1), and substitution proves (2). No maximum-matching theorem or generic-position hypothesis is needed.

For the rational-denominator corollary use delta=36 epsilon^2. Every strictly positive rational gap of a squared length with reduced denominator q<=1/delta is >=1/q>=delta (subtracting 1 does not change the denominator). No fine edge exists under the arithmetic assumption, so (1) forces 0>=m-6f. If m>6(tau-1), this contradicts the finite missing-component surplus bound f<=tau-1, proving the conditional exact original triangle statement.

## Scope and remaining obligation

This uses the exact original optimizer only through the earlier simultaneous replacement surplus inequality and triangle-freeness, not a contact-minimal substitute. For m a positive fraction of n and tau=O(sqrt(n)), (2) yields a positive-density matching of original nonunit pairs with squared gaps O(epsilon^2); their reduced rational denominators (if rational) exceed 1/(72 epsilon^2). The result complements the unconditional n/19 near-edge matching rather than replacing it. It does not establish near alignment at epsilon=O(1/D), many finite missing-component sites, independent vacancies or rational denominator bounds in arbitrary original optimizers. In particular it neither eliminates arbitrary irrational gaps nor proves the unrestricted exact conjecture. No native Lean claim or upstream filing.
