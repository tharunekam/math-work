# A sharp ray lies entirely inside the original C00 stratum

The proposed unordered edge threshold 1/50 cannot be uniformly improved even after imposing every strict registration hypothesis and all five low core-pair constraints of W113 cell 00. There is an explicit family of fully positive rational capacities whose optimal half costs approach 1/50 from below. The limit graph is the classical balanced five-cycle. The location of this extremal family inside the registered cone is the point of the construction.

Use flat indices p0,…,p4,t0,…,t7 in this order. The five vertices (0,5,6,7,8) induce a cycle in that order. Let c place 1/5 at each of these vertices and zero elsewhere, let u place 1/13 everywhere, and let wε=(1−ε)c+εu for 0<ε≤1.

## Every interior point satisfies the actual guards

All coordinates are positive and their sum is 1. The three required exterior comparisons hold at both endpoints. The core mass is between 1/5 and 5/13, below 1/2. All five crown pair masses are at most 1/5<11/50. An independent set meets the five-cycle in at most two vertices, and meets the entire Vega13 in at most five. Its wε mass is at most (1−ε)·2/5+ε·5/13<2/5. In particular the strict condition is recovered at every ε>0.

Write B for the ordered edge form. The three full-vector coefficients B(c,c), B(c,u), B(u,u) are 2/5, 23/65 and 56/169. Each exceeds 4/25, so their convex quadratic combination B(wε,wε) does as well. The program c00_sharp_ray.py checks the full adjacency, all 177 independent sets, every core pair, the exterior comparisons, and the exact rational mixed coefficients against the registered graph.

## The boundary optimum and the continuity bound

Write a,b,c,d,e for independent inclusion probabilities at the five vertices of a cycle. For every deterministic subset S, e(S)≥|S|−2: deleting one endpoint from each induced edge leaves an independent set, which has size at most two. Taking the product distribution gives the inequality

    ab+bc+cd+de+ea ≥ a+b+c+d+e−2.

Equivalently, the difference of the two sides is the sum over subsets S of the nonnegative coefficient e(S)−|S|+2 multiplied by the probability of S. The 32 integer coefficients are recorded in c00-sharp-coefficients.json, and C5Polynomial.lean writes out just the 22 nonzero terms. Scaling by five shows that any half of the capacity vector c has unordered energy at least 1/50. Two whole nonadjacent cycle coordinates and a half coordinate incident to one of them achieve equality.

Let M(v) be the minimum unordered half energy for a probability capacity vector v. It exists by compactness. The clipping and redistribution argument in Four-policy-ball.md gives |M(v)−M(w)|≤‖v−w‖₁/4. Since ‖c−u‖₁=16/13,

    M(wε) ≥ 1/50 − (4/13)ε.

## An upper witness below 1/50

At c and u choose respectively the following two halves in flat order:

    s₀ = (2,0,0,0,0,0,2,0,1,0,0,0,0) / 10
    sᵤ = (2,2,0,0,2,0,2,0,1,0,2,2,0) / 26.

Their convex interpolation is a feasible half under wε. The ordered edge coefficients B(s₀,s₀), B(s₀,sᵤ), B(sᵤ,sᵤ) are 1/25, 3/130 and 6/169. The last two are strictly below 1/25, so for every ε>0 the interpolated unordered cost is strictly below 1/50. The displayed upper and lower bounds squeeze M(wε) to 1/50 as ε tends to zero. This conclusion needs neither the full C00 native aggregate nor any conjectural inequality for the rest of the cell.

For instance ε=1/1000 gives an explicit strictly admissible rational C00 vector whose half cost is at least 32/1625 (approximately 0.0196923), while its displayed feasible half costs strictly less than 0.02. Any proposal to close all of C00 with an absolute positive margin below 1/50 therefore fails on this family.
