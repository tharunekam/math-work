# A sparse-half neighborhood of a uniform five-cycle in any triangle-free graph

Let G be a finite simple triangle-free graph. Give its vertices nonnegative real capacities of total one. If some five-cycle has capacity **at least 5/27 at every one of its five vertices**, the graph has a half of unordered edge energy at most **1/50**. Equality holds precisely when the positive support is a complete blow-up of a five-cycle with each of its five classes of mass 1/5.

No hypothesis is imposed on the number, masses or adjacencies of the vertices outside the given cycle, apart from triangle-freeness. The constant 5/27 is a sufficient threshold. The argument does not assert that this threshold is optimal.

## Interpolation statement

Let c put 1/5 on each vertex of a five-cycle and zero elsewhere. For any other capacity vector q of total one, define w=(1−t)c+tq. The assertion holds for 0≤t≤2/27. Taking t=2/27 gives the stated coordinate threshold. Conversely every weighting meeting that threshold has this representation at t=2/27.

Write Q(a,b)=∑a_x b_y over ordered adjacent pairs (x,y). A half has total mass 1/2 and lies coordinatewise between zero and its capacities. Its unordered energy is Q(a,a)/2. Label the fixed cycle cyclically modulo five. In a triangle-free graph every original vertex has an independent subset of this cycle as its neighborhood on the cycle. Its size is zero, one or two. Write e0 and e1 for the q-masses of the zero- and one-neighbor vertices and e=e0+e1.

A vertex seeing two cycle vertices has exactly the cycle-neighbor set N(l) of one cyclic label l. A vertex seeing a single cycle vertex may be assigned either of two labels whose N(l) contains that neighbor. These two possible labels are nonadjacent on the cycle. A vertex seeing none may be assigned any label. Any such assignment gives five class masses w_l for the direction q. In the rest of this proof the symbol w_l refers to these directional class masses, not to a capacity on an individual vertex of the interpolated graph.

## A choice among ten labelings

For a directed nonedge (i,j) of the cycle choose allowed labels maximizing the score 2w_i+w_j. Equivalently, give each vertex the allowed label of largest individual score, with arbitrary tie breaking. Do this separately for each of the ten directed nonedges, and retain a maximizing pair and its labeling. Put

    M = 2w_i+w_j−3/5.

A two-neighbor vertex has average score 3/5 over the ten directed nonedges. For a one-neighbor vertex, four directed nonedges start at an allowed label and another two end at an allowed label without starting at one. Its average best score is therefore 1. The average for a zero-neighbor vertex is 2. Summing with the physical masses gives

    M ≥ (2/5)e1 + (7/5)e0 ≥ (2/5)e.

When e=0 the labeling is fixed. If its class masses are nonuniform, M>0. Indeed the mean over the ten scores is 3/5 and equality in all ten forces w_i=w_j along every nonedge by comparing the two directions. These five nonedges form a connected cycle.

## The two physical halves

For any directed nonedge (a,b), let d be the other nonneighbor of a. Take the half u for c that gives 1/5 to each of a,b and 1/10 to d. It has Q(u,u)=1/25. The amounts of u in the neighbor sets N(a), N(b), N(d) are respectively 0, 1/10 and 2/10. An original vertex assigned label l sees at most the u-mass in N(l).

If some two nonadjacent classes sum to at least 1/2, direct their pair (a,b) from the heavier class. Select a half v for q by taking the required mass in class a first and then in b. Thus Q(u,v)≤1/40. Also Q(v,v)≤1/8 by the weighted triangle-free edge bound. For completeness, if h is the total selected mass and d_x its amount adjacent to x, then d_x+d_y≤h on every edge. Write E=Q(v,v)/2. Summing the edge inequalities with weights v_x v_y gives ∑v_x d_x²≤hE. Cauchy–Schwarz gives Q(v,v)²≤h∑v_x d_x², so Q(v,v)≤h²/2. Here h=1/2.

The physical half s=(1−t)u+tv fits w. In this case

    Q(s,s)−1/25 ≤ −(3/100)t(1−t)+(17/200)t².

This is strictly negative for 0<t≤2/27, and nonpositive through t=6/23.

It remains to consider the retained labeling for which every nonedge pair sums to less than 1/2. The two neighbors of i are themselves nonadjacent, so the three classes i,j,k, where k is the other nonneighbor of i, have total mass greater than 1/2. Define v by taking all of i and j, then taking 1/2−w_i−w_j from k. Within a class this remaining amount may be selected proportionally. Use u for the directed nonedge (i,j). The original mixed cost satisfies

    Q(u,v) ≤ (w_j+2(1/2−w_i−w_j))/10 = 1/25−M/10.

Two vertices of genuine two-neighbor types whose assigned labels coincide or are nonadjacent share a cycle neighbor. Triangle-freeness forbids an edge between them. On the selected classes i,j,k the only possible edge between genuine two-neighbor types is therefore between j and k. All other original edges have an exceptional endpoint. If the selected exceptional mass is e', the ordered mass of pairs touching it is at most 2e'(1/2−e')+(e')²≤e'≤e. Hence

    Q(v,v) ≤ 2w_j(1/2−w_i−w_j)+e
            = 1/25−(w_j−1/5)²−w_j M+e.

Consequently

    Q(s,s)−1/25
        ≤ −t(1−t)M/5 + t²(e−(w_j−1/5)²−w_j M)
        ≤ e t (t−(2/25)(1−t)) − t²((w_j−1/5)²+w_j M).

The right side is nonpositive for t≤2/27. If e>0 and t>0 it is strictly negative throughout the closed upper endpoint as well: M>0 and the two quantities (w_j−1/5)² and w_j M cannot both vanish. If e=0 and the class masses are nonuniform, the preceding mixed bound is strict and Q(v,v)≤1/25, also giving strictness.

The mixed inequality by itself has a consequence for arbitrary directions without any radius restriction. For every q there are physical halves u for c and v for q satisfying Q(u,u)=1/25 and Q(u,v)≤1/25. Thus the upper right directional derivative of the minimum unordered half energy at c is nonpositive. For every exceptional or unbalanced direction the estimates above exhibit a strictly negative derivative bound.

## Equality

When e=0 and all five directional class masses are 1/5, the interpolated class masses are also 1/5. All edges in the positive support respect the cyclic classes. In a complete balanced blow-up, sum any original half by class. This gives a five-cycle half of the same energy, and every feasible five-cycle half lifts proportionally. A minimum in that five-coordinate box occurs with at most one coordinate strictly between its endpoints. Indeed, varying any two such coordinates with fixed sum makes their unordered energy an affine or concave quadratic function, so a minimizing endpoint can be chosen successively. The resulting half fills two classes completely and a third halfway. If the full classes are adjacent, they already cost 1/25 unordered. If they are nonadjacent, the third class sees at least one of them, costing at least 1/50. The half u above attains that value.

If the positive support omits an edge between two adjacent positive classes, choose a minimum five-cycle pattern occupying those classes in full and halfway, respectively. Such a pattern exists by rotation and reflection of u. Lift it proportionally. Its energy falls strictly below 1/50 because the omitted pair would have contributed one half of the product of its two positive capacities. This proves both directions of the equality statement. At t=0 the positive support is the original balanced cycle.

## Exact finite replay

Run `node check-uniform-five-cycle-neighborhood.mjs`. The checker reconstructs every possible neighborhood on a five-cycle and the ten original ordered halves. It verifies the labeling averages directly. It checks all 184,756 eleven-type mass compositions of denominator 10 and another 330,876 profiles of denominator 25, including one-unit exceptional perturbations of all five-class profiles. For each profile it constructs a half, checks the mixed cost against actual cycle adjacencies and bounds the other ordered edges, including every pair touching an exceptional vertex. There are 10,649 uses of the three-class construction. Both equality profiles are balanced. All quantities are bounded integers. The proof for arbitrary real weights is the argument above.
