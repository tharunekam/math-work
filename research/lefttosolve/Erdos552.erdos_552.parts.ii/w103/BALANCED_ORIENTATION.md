# Spanning even regular subgraphs by balanced orientation and Hall's theorem

Fix a real constant C≥0. There is an integer K(C) such that every sufficiently large simple C₄-free graph G with N vertices and minimum degree d≥√N−C has a spanning even-regular subgraph of degree at least d−K(C). The proof uses balanced orientations and Hall's marriage theorem. It establishes the bounded-loss regularity consequence used for the all-orders reduction. The sharper d−2 bound in the W103 regular-factor note uses a different argument.

## Undirected incidence estimates

Write Δ for the maximum degree. Counting length-two paths from a vertex with Δ neighbors gives Δ(d−1)≤N−1 since different paths end at different vertices. Thus N≤(d+C)² gives Δ≤d+D for an integer D depending only on C, once d is large. Also d(d−1)+1≤N, so N/d²→1 as N→∞. All estimates below are uniform in this regime.

For vertex subsets X,Y of sizes x,y, let E(X,Y) count ordered adjacent pairs in X×Y, with pairs originating from X. The two sets may overlap. Put c_v=|N(v)∩Y|. Distinct vertices in Y have at most one common neighbor, so
$$
\sum_v c_v(c_v-1)\le y(y-1),\qquad dy\le\sum_v c_v\le\Delta y.
$$
Then
$$
\sum_v(c_v-dy/N)^2\le(\Delta-1)y+(N-d^2)y^2/N\le M_C d y.
$$
For the last inequality use y≤N and max(0,N−d²)≤2Cd+C². Cauchy on X now gives
$$
|E(X,Y)-dxy/N|\le\sqrt{M_C dxy}.\tag{1}
$$

## An orientation with balanced degrees

Pair the odd-degree vertices, add one auxiliary edge for each pair (parallel edges are allowed in the intermediate graph), orient each Eulerian component along an Euler tour and remove the auxiliary edges. The resulting orientation B of G has indegree and outdegree differing by at most one at each vertex.

Take any fixed integer L≥200(D+3) and let k be the greatest even integer ≤d−2L−2. For large d this is nonnegative and d−2L−3≤k≤d−2L−2. Write ℓ=k/2. To leave ℓ incoming and ℓ outgoing arcs at every vertex we must delete
$$
a(v)=d_B^+(v)-\ell,\qquad b(v)=d_B^-(v)-\ell.
$$
The two totals agree, and L≤a(v),b(v)≤L+D+3≤1.005L. Put B₀=L+D+3 and β=1.005.

## Unit capacities and Hall's theorem

Write a(S), b(T) for demand sums and e_B(S,U) for the number of oriented arcs with tail in S and head in U. A set of arcs realizing the two demands exists whenever, for every S,T⊂V,
$$
a(S)\le b(T)+e_B(S,V\setminus T).\tag{2}
$$
Here is a direct reduction to ordinary finite marriage. Take a(v) left clones for each v, b(w) right clones for each w, and one additional vertex e_L on the left and e_R on the right for every arc e=(v,w). Join each left clone of v to e_R, join e_L to e_R, and join e_L to all right clones of w. Both sides have the same size. A perfect matching pairs an arc's two additional vertices to each other, or pairs each to a clone. The latter arcs form the required deletion set. For Hall's inequality, adding the other identical clones whenever a clone occurs does not change the neighborhood. Consider a candidate set consisting of all left clones at S and the vertices e_L for e in an arc set J. Put T=heads(J) and O(S)={e:tail(e)∈S}. Its neighbors number |O(S)∪J|+b(T). After canceling |J| from both sides of Hall's inequality it suffices that a(S)≤b(T)+|O(S)∖J|, which follows from (2). This also covers zero clone multiplicities by taking S to be the actual origins of occupied clones.

## Checking every cut

Set U=V∖T, s=|S|, t=|T|, u=|U|. Consider a prospective failure of (2). The common positive demand excess satisfies
$$
0<a(S)-b(T)=b(U)-a(V\setminus S)\le B_0\min(s,u).
$$
Consequently s,u>0 and t<βs, N−s<βu. We show directly that the arc count on the right of (2) exceeds this excess for all large d.

If s≤N/4, the balanced outdegree condition and (1) imply
$$
e_B(S,U)\ge(d-1)s/2-E(S,T)\ge s\big((d-1)/2-\beta d/4-\sqrt{M_C\beta d}\big)>B_0s.
$$
If u≤N/4 the same calculation for indegrees bounds e_B(S,U) below by (d−1)u/2−E(V∖S,U)>B₀u.

Now take s,u>N/4. Put H=S∩U, Z=V∖(S∪U) and X=S∖U. If h=|H|≥N/200, each internal edge of H supplies an arc from S to U, and (1) yields
$$
e_B(S,U)\ge\tfrac12(dh^2/N-\sqrt{M_Cd}\,h)>B_0N
$$
eventually. If h<N/200, write z=|Z| and x=|X|. From t<βs,
$$
z=t-s+h<N/100,\qquad (49/200)N<x<(3/4)N.
$$
Balanced vertex degrees imply the outgoing cut of X has size at least
$$
(E(X,V\setminus X)-x)/2\ge\tfrac12(d x(N-x)/N-\sqrt{M_C d x(N-x)}-x)\ge (49/1600-o(1))dN.
$$
The complement of X is U∪Z, a disjoint union, and at most Δz≤(1/100+o(1))dN arcs enter Z from X. All the other outgoing arcs from X enter U. Hence e_B(S,U)≥(49/1600−1/100−o(1))dN>B₀N. This completes (2).

Delete the selected arcs and forget their orientation. Every vertex then has degree 2ℓ=k, and the spanning subgraph is still C₄-free. One may take K(C)=2L+3.

The component-normalization proof in HALF_EDGE_GADGET.md and its verified lemmas concern the general f-factor theorem needed for the complementary approach with loss at most two. This orientation construction gives a fixed loss depending on C.
