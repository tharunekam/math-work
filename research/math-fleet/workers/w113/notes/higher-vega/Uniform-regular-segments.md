# Sparse halves between the uniform and regular weightings at every Vega index

For each integer i ≥ 2 let V be the original graph Υᵢ⁰⁰. Write u for its uniform probability weighting and q for its normalized regular blow-up weighting described below. Every w on the segment [u,q] admits a half of unordered edge cost **strictly below 1/54**. The construction takes place on V itself and uses at most one partially occupied vertex. Every probability weighting at total variation distance at most 2/675 from this segment has a half of cost strictly below 1/50. Both conclusions pull back along any graph homomorphism by using the same fraction in each occupied fibre.

The interval and its full-dimensional neighborhood occur at arbitrarily large indices. This gives original cases of the higher-Vega target Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.

## Capacities and notation

Number the 3i−1 core vertices cyclically from 0. The core edges have forward difference i,…,2i−1 modulo 3i−1. The consecutive blocks A,B,C have sizes i,i,i−1. The exterior ring is 0,…,5 in cyclic order, followed by poles x and y. Opposite ring pairs 0,3 and 1,4 and 2,5 attach respectively to the three blocks. The poles are adjacent, x attaches to even ring vertices, and y attaches to odd ones.

The integer regular capacities are 3 at core vertices except for the two unit capacities at 0 and 2i−1. Ring vertices 0,1,3,4 have capacity 3i−2 and ring vertices 2,5 have capacity 3i−3. Both poles have capacity 1. The total is 27i−19. Every core neighborhood of a vertex of A or B contains one exceptional unit inside the core. A vertex of C sees neither exceptional position inside the core. Their full neighborhood masses are consequently (3i−2)+2(3i−2) and 3i+2(3i−3), respectively. Each ring vertex and pole sees mass 2(3i−2)+(3i−3)+1. All degrees are 9i−6.

Use any nonnegative combination of the unit capacities (coefficient a) and the above regular capacities (coefficient b), with a+b>0. Normalization describes the whole segment. Write

    T = (3i+7)a + (27i−19)b,    c = a+3b,    x = a+b,
    h = a+(3i−2)b,               l = a+(3i−3)b,
    B = ia+(3i−2)b.

Here T is the total, c the ordinary core capacity, x both a pole capacity and the exceptional core capacity, h,l the two ring capacities, and B the mass of each of the first two core blocks. Costs below use the displayed unnormalized capacities and must be divided by T².

## The induced matching

Take all of block B and the two heavy ring vertices 0,3. The remaining allowable ring vertices 2 and 5 form just the two edges 3–2 and 0–5 with these choices. They have no neighbors in the selected core. The mass still required is

    d = T/2−B−2h = ((i+3)a+(9i−7)b)/2.

When d≤2l, fill d from 2,5 in that order. The cost is exactly hd. This branch is feasible precisely when (i−1)a≤(3i−5)b.

For i≥3 put k=i−3. The coefficients of a², ab, b² in T²−54hd are, respectively,

    9k²+69k+94,    81k²+318k+310,    27k+64.

At i=2 the coefficients are 34,73,37. Each is positive. This proves the strict estimate on this branch. In particular the regular weighting at every index has a half of cost (3i−2)(9i−7)/(2(27i−19)²). At a regular weighting every half has the same cost as its complement, since the linear term in the difference of the two costs is the common degree times half of the total mass.

The same induced matching also gives a test for arbitrary weights, requiring five aggregated capacities. Write t for the total on any one core block. Take the four ring vertices attached to the other two core blocks. Their induced graph consists of two disjoint edges. On edge j write Hⱼ≥Lⱼ for its two capacities, numbered so H₁≤H₂. If t+H₁+H₂+L₁+L₂≥1/2, put d=(1/2−t−H₁−H₂)₊. The minimum cost of a half using just this induced graph is

    H₁ min(d,L₁) + H₂ max(0,d−L₁).

Indeed an edge whose selected mass is s contributes zero up to its larger capacity H, then has minimum cost H(s−H). At fixed s the endpoint saturating the larger coordinate wins because (H−L)(s−H−L)≤0. Fill the isolated block and both zero-cost ranges first, then use the two paid ranges in increasing order of rate. Restricting this expression to values ≤1/50 gives a directly testable arbitrary-weight case at every index, with no conditions on the distribution within any core block. In particular all reweightings that preserve the regular total on B and the regular weights of the four indicated ring vertices inherit the same strict regular upper bound; the remaining coordinates may vary throughout the probability simplex subject to those totals.

## The consecutive core block

Suppose d>2l and i≥3. Take all of exterior 2,5,x,y, all of A, and mass

    r = ((i−1)a+(9i−7)b)/2

from the start of B in increasing order. The four chosen exterior vertices contribute x²+2lx. Their ring vertices attach only to C. The chosen core mass has no exterior edges. The inequality r≤B is equivalent to (3i−3)b≤(i+1)a. It follows from (3i−5)b<(i−1)a and (i+1)(3i−5)−(i−1)(3i−3)=4(i−2)≥0.

The cost of adding one unit of mass at the j-th vertex of B, counted from zero, is (j+1)c−2b. Exactly the first j+1 vertices of A are adjacent to it. Each B vertex has capacity c except its last vertex, whose smaller capacity truncates the final interval. Put z=r/c and let θ be its fractional part. Summing the marginal costs therefore gives

    E_core = r²/2 + (c/2−2b)r + c² θ(1−θ)/2
           ≤ r²/2 + (c/2−2b)r + c²/8.

Let U be this last upper bound plus x²+2lx. The coefficients of a², ab, b² in 4(T²−54U), in order, are

    9k²+222k+133,    162k²+1164k+1186,    729k²+2862k+2605.

Every term is nonnegative and the three constant coefficients are positive. This proves the claim for i≥3. At a pure uniform weighting this same physical half has the sharper cost (i²+23+1_{i even})/(8(3i+7)²).

At i=2 and d>2l, one has a>b. Take all of B and all four ring vertices 0,2,3,5, then add (a−b)/2 at x. This is feasible since the pole has capacity a+b. Its cost is 2hl+(h+l)(a−b)/2. Subtracting 54 times this cost from T² gives 7a²+19ab+118b², proving strictness also in this case.

## Perturbations and exact low-index minima

Let m(w) be the least unordered edge cost at mass one half. Two probability capacities at total variation distance t satisfy |m(w)−m(w′)|≤t/2. To see this, trim an optimal half to fit w′. It loses mass δ≤t. Refill to one half within the new capacities. The added edges have mass at most δ(1/2−δ)+δ²/2≤t/2. Reverse the roles of the two weights. Since 1/50−1/54=1/675, this gives the stated closed total-variation neighborhood.

For regular index 3 the constructed value is the exact minimum 35/1922. The companion integer replay checks all 524,288 possible mask/pivot positions on the sixteen labelled vertices, covering every box vertex. Here a mask/pivot position includes its required remaining half-mass and infeasible positions are discarded. For regular indices 2,4,5 the exact respective minima are 22/1225, 145/7921 and 247/13456. The verifier uses the fact that moving selected mass between two unsaturated vertices gives a concave quadratic. Repeating at a cheaper endpoint leaves at most one unsaturated coordinate. The all-index inequalities above are symbolic and independent of these exact finite minima.
