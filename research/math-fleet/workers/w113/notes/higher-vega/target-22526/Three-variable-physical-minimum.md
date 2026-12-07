# Exact three-variable minimum on the physical 22526 target

Fix nonnegative real capacities on the twelve original sites
`1,2,3,4,5,6,7,8,9,10,12,14`. Let H be the required mass, between zero and the sum of the capacities. We minimize the unordered sum of products on original edges among all selected weights between zero and their capacities and of total mass H. The sparse-half problem has H=1/2 for capacities of sum one.

## Physical expression

The independent set I consists of original sites 3,4,5,8,10. Write a,b,c,d,e for their selected masses, respectively. Set g=s1+s2, h=s7+s6, u=s1, v=s7, r=s12, q=s14 and z=s9. On the other seven sites the induced graph is the path 1–6–2–7, the edge 12–14 and the isolated vertex 9. Their neighborhoods in I, in the order 1,2,6,7,9,12,14, are (4,5,8), (5,8), (3,10), (3,4,10), I, (3,4,5), (8,10). Consequently the complete unordered energy is

    gh − uv + rq + a(h+r) + b(u+v+r) + c(g+r) + d(g+q) + e(h+q) + z(a+b+c+d+e).

This identity includes every physical edge with coefficient one. In particular, the only missing edge between the two sides of the four-vertex path is 1–7.

## The seven-vertex restricted minimum

If the exterior has total capacity at least H, and H≤w9, the restricted minimum is zero. Otherwise select all z=w9: transferring some selected mass to an isolated vertex cannot increase the energy. Put a'=w1, b'=w6, c'=w2, d'=w7 and take x=max(w12,w14), y=min(w12,w14). Fix g,h and set k=H−z−g−h. Their region is 0≤g≤a'+c', 0≤h≤d'+b' and 0≤k≤x+y. The optimal selections on the path fill its endpoints 1 and 7 first, since the path energy is gh−uv and the two endpoint masses can be maximized independently. On the single edge the least product is attained by filling its larger endpoint first; the product then is x(k−x)₊. The exact restricted minimum is therefore the minimum of

    gh − min(g,a')min(h,d') + x max(0,k−x).

Only intersections of two nonparallel lines from g∈{0,a',a'+c'}, h∈{0,d',d'+b'}, k∈{0,x,x+y} need to be tested, with infeasible points discarded. Each resulting region has an interior polynomial with mixed coefficient zero or one and no squares in g,h. Within a region, a horizontal restriction is affine; hence an interior minimizer may be moved to a boundary. Along a horizontal or vertical boundary the restriction is affine; along a constant-sum boundary it is concave, since the mixed coefficient is nonnegative. A minimum thus occurs at a subdivision vertex, including in lower dimension. The explicit capacity-respecting vector and its exact energy are returned by `forestMinimum`.

## The full minimum

Prescribe g=s1+s2, h=s7+s6 and k=s12+s14; the possible ranges are respectively [0,w1+w2], [0,w6+w7] and [0,w12+w14]. Put A=∑(i∈I)w_i. Retain the triple only if [0,w9] intersects [H−g−h−k−A, H−g−h−k]. This is precisely feasibility.

For each triple, enumerate the endpoints of three intervals:

- u in [max(0,g−w2),min(w1,g)].
- v in [max(0,h−w6),min(w7,h)].
- r in [max(0,k−w14),min(w12,k)], with q=k−r.

To see that the eight choices suffice, hold all other selected masses fixed. The original energy is affine separately in u and v, and has quadratic term −r² when varied in r at fixed k. Their individual constraints are independent intervals. Moving each, in turn, to a minimizing interval endpoint maintains feasibility and never increases the energy. This argument applies when the other six selected masses are fixed at a genuine global minimum, so the simultaneous enumeration includes an optimum.

The five prices of central sites 3,4,5,8,10 are h+r, u+v+r, g+r, g+q and h+q. For each candidate z in the feasible interval above, fill central sites in increasing price order up to their capacities, to mass J=H−g−h−k−z. Ties have no effect on the resulting value. The central contribution equals the linear knapsack optimum at J plus zJ. The knapsack optimum is affine on each interval between successive sums of the sorted capacities. On each resulting interval in z, the term zJ is concave, with coefficient −1 for z². Thus check both feasible endpoints and each feasible z for which J is one of those prefix sums. This proves that the original full minimum equals the minimum over **three real variables** g,h,k of a finite, explicit physical selector table. The method works at ties, zero capacities and boundary masses.

An optional finite reduction follows from elementary box rounding. If two coordinates of a feasible selected vector are interior, vary them in opposite directions at fixed sum until one reaches 0 or its capacity. The quadratic coefficient is −1 if they are adjacent, and zero otherwise. Iterating yields a global minimizer with at most one nonendpoint coordinate. Consequently at least two of g,h,k are sums of a subset of their physical pair's capacities (four possibilities each). The third total either has this property too, or it equals H less the fixed two pair totals and a subset sum of the other six capacities, consisting of I and 9. This restricts the outer minimization to at most 4³+3·4²·2⁶ exact triples. It also permits a search with two fixed totals and one continuous parameter.

The identity and reductions hold for arbitrary capacities. An upper bound of 1/50 on every normalized capacity vector would additionally require exhibiting a suitable triple for every vector. The present formula supplies an exact evaluation for each triple and for the seven-site restricted minimum.

## Independent checks

Run `node exact-central-projection.mjs`. The first test checks all 78 monomials of the full physical quadratic form, all feasible masses for every exterior capacity vector in {0,1,2}⁷, and 12,000 other integral profiles. It compares the exterior formula against literal original endpoint enumeration and verifies each constructed selector's mass, box and original energy. The second test uses 6,000 genuine fixed triples and enumerates every integral feasible 12-site selection on them. All 1,145,438 resulting physical allocations agree on the optimum. The mathematical proof above covers real capacities and selections independently of these finite checks.
