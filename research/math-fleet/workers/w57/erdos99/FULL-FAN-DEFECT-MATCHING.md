# Full-fan obstruction: a matching strictly above one third

2026-12-09 UTC; w57 generation 2. Written mathematics, not Lean-verified or independently reviewed. Inputs: DEFECT-MATCHING-SIX.md (finite subset incidence bound and Tutte–Berge), NEAR-FACE-PACKING.md (short planar graph), NEAR-PERFECT-TRIANGLE-PACKING.md (full-fan count and bulk density). No new assumptions on the original optimizer's contact skeleton.

## Statement

Let A be a triangle-free one-separated finite planar set of n sites (triangle-free means no exact unit equilateral triple). For 0<delta<=1/20 let G be its short-edge graph with threshold R=1+delta, H its spanning subgraph of strictly nonunit short edges, e=|E(G)|, b=3n-e, F the family of actual bounded triangular faces, f=|F|. Write B for the number of sites not incident to six distinct such faces. Then, for n>=3,

    59 nu(H) >= 2n + 9f - 11B >= 20n - 84b + 36.       (1)

Moreover any vertex cover S of H satisfies

    5|S| >= f - B >= 2n - 8b + 4.                      (2)

Thus along every sequence of large ORIGINAL triangle-free optimizers with delta->0 and D*delta->infinity,

    nu(H)/n >= 20/59 - o(1),  tau(H)/n >= 2/5 - o(1).

The first constant is strictly greater than 1/3 (by 1/177). A matching chooses edges rather than disjoint triangles, so its bound can exceed the maximum triangle packing fraction. The second result is an independent strengthening of the arithmetic exceptional-site threshold. Both are necessary conditions, not an unrestricted exact triangle proof.

## 1. Two exact geometric full-fan obstructions

The prior plane short graph proof gives degree at most six. Every triangular face has a strictly nonunit edge, since the original sites are triangle-free. At a good site (incident to six bounded triangular faces), the six consecutive neighbors v_1,...,v_6 exhaust the short neighbors and all successive sectors are triangles, so the cyclic sector angles theta_i lie in (0,pi) and sum to 2pi. The rim edges v_i v_{i+1} all exist (cyclic indices).

(a) At least one spoke is strictly nonunit. Otherwise every radius is 1, and separation of each successive pair implies theta_i>=pi/3; the absence of an exact unit triangle makes all six inequalities strict, an impossibility.

(b) At least one rim edge is strictly nonunit. Otherwise for each pair of successive radii a,b>=1 and unit rim chord the cosine law gives cos(theta_i)=(a^2+b^2-1)/(2ab)>=1/2: indeed a^2+b^2-ab=(a-b)^2+ab>=1. Equality occurs only if a=b=1. Hence theta_i<=pi/3 for each sector; their sum forces equality throughout and yields exact unit triangles, again impossible.

These arguments are exact even at arbitrarily small positive delta. They exclude the two possible ways a full near-triangular fan could concentrate all its nonunit edges solely in the rim or solely in the spokes.

By the previous face count f>=2e+4-4n=2n-2b+4 and at most six faces incident at a vertex, B<=6n-3f<=6b. Only these combinatorial estimates and the finite subset bound below are taken from the prior written notes.

## 2. Vertex covers (independent result)

Every face contains at least one vertex of any H-vertex cover S. For every good x in S, (b) gives a rim H edge and hence a short neighbor in S. The short edge from x to that neighbor lies in two distinct triangular faces (full fan at x). Each contains at least two S vertices. Let r_T be the number of S vertices of face T. The sum of r_T over faces with r_T>=2 is at least 2(|S|-B), by counting the two incidences just obtained for each good x in S (a negative lower bound causes no issue). For r_T>=2, r_T-1>=r_T/2, so

    6|S| - f >= sum_T (r_T-1) >= |S|-B.

This proves (2). Unlike an arbitrary vertex cover of a hypergraph of near triangles, a cover of the nonunit graph has the extra full-fan requirement. If all near distances outside a set S of exceptional sites are arithmetically quantized to exact unit, S is an H-cover; (2) then contradicts |S|<(2/5-o(1))n. It is not asserted that optimality itself provides such a set.

## 3. Strengthened Tutte–Berge accounting

Choose X as in the finite-graph Tutte–Berge formula:

    nu = x + sum_C floor(|C|/2),  x=|X|,

where C ranges over components of H-X. Let i be the number of singleton components, v=n-x-i the total sites in nonsingleton components, c the number of odd nonsingleton components, and c3 the number of size-three components. Then

    nu = x+(v-c)/2.

By (a), a good singleton has an H-neighbor in X. Each X vertex has short degree <=6, so i<=6x+B and v>=n-7x-B.

For a component C define F_C to be all faces of G with at least two vertices in C, as in DEFECT-MATCHING-SIX.md. The previous finite subset lemma gives |F_C|<=3|C|-3 for nonempty C, hence |F_C|<=6 floor(|C|/2). There is a strict extra saving of two when |C|=3: if there are at most two short edges within C then each contributes at most two incidences, so |F_C|<=4. If all three short edges exist, their triangle is a bounded actual face (no other site can lie in the closed triangle because its sides are <=R and R^2/3<1, as in the prior note). Counting the three edge incidences gives at most six, with that face counted three times rather than once. Thus |F_C|<=4 also in this case. Singleton components have F_C empty.

Let F_X consist of faces meeting X. Every other face has an H-edge whose endpoints belong to one component C; assign it to that component. Write a_C for the number so assigned. The assignment is unique because any two edges of a triangle share an endpoint; each assigned face belongs to F_C. Also no face belongs to F_C for two different components because that would require at least four vertices. Therefore the total slack decomposes exactly:

    6nu-f = (6x-|F_X|) + sum_C (6 floor(|C|/2)-a_C).

The component slack is at least 2c3 plus the number of faces in the disjoint union over C of F_C intersect F_X, since assigned faces lie outside F_X. We now show that the X slack plus this latter count is >=x-B.

Partition the good vertices of X into two classes:
* Class A: those with a short neighbor in X. Each such vertex has at least two distinct incident triangular faces meeting X at least twice. With r_T=|T intersect X|, the X slack is >=sum_{T in F_X}(r_T-1), which is at least half the sum of r_T for r_T>=2. Hence it is at least the number of class A vertices.
* Class B: those without any short neighbor in X. By (b) the rim has an H edge between two non-X vertices in the same C. Its triangle with the center has exactly one X vertex and belongs to F_C intersect F_X. Distinct class B vertices give distinct such faces because there is exactly one X vertex per chosen face.

These charges do not double count any slack: class A uses only the X slack, class B uses only the component slack beyond the base saving 2c3. Consequently

    6nu-f >= x-B+2c3.                                  (3)

Finally c<=c3+(v-3c3)/5, since odd nonsingleton components other than triples have at least five sites. Thus

    5nu >= 5x+2v-c3 >= 2n-9x-2B-c3.
    9x+c3 <=9(x+2c3) <=9(6nu-f+B).

Substitution gives 59nu>=2n+9f-11B. The previous bounds on f and B give (1). All quantities concern the original finite set, without choosing a different minimizer.

## 4. Quantitative corollaries and limits

The existing disk-overlap inequality for original global optimizers with D>=160 gives b<=7n/(D delta) (bulk density n>=pi D^2/(2sqrt(3))). Hence

    nu/n >= 20/59 - 588/(59 D delta) + 36/(59n),
    tau/n >= 2/5 - 56/(5 D delta) + 4/(5n).

With delta=log(D)/D these give errors O(1/log D), faster than the chart-based triangle coverage estimate but for H-matchings and H-covers, not for triangle packings. Each matching edge has squared length in (1,(1+delta)^2], excluding simultaneously every positive integer denominator q<1/(2delta+delta^2)~D/(2 log D). For any fixed epsilon>0, if an original optimizer has a set of <=(2/5-epsilon)n exceptional sites outside which every near pair has squared distance with such a denominator, it must have an exact unit triangle for all sufficiently large D. Otherwise the exceptional set is an H-cover, contradicting (2).

At fixed delta=8/D the displayed error bound is too weak to improve the earlier fixed-tolerance formal n/14 and n/19 results; those remain separate. These estimates use only asymptotic bulk optimality, not a strict global exchange. In particular an arbitrarily slightly expanded triangular lattice can have all short edges nonunit and satisfy these necessary conditions. The missing implication is control of exact arithmetic or a diameter-shortening deformation from true fixed-cardinality global optimality. No Lean checker, exact root proof, or upstream submission claimed.
