# Realizable wheel matching: a strict improvement on the abstract one-third barrier
Written w57 supporting research, December 13 2026. Root open; no new Lean replay. Based on cf9df28ae3dd6da5535eccf49c6117e7ce8cc93c (Voronoi wheels) and 80a030903df890bbe324ee2ddfadcbbc650bebe6 (hull incidence and Tutte–Berge). The following uses actual Euclidean unit/nonunit lengths, not arbitrary triangle-hitting labels.

## Statement
Let A be a finite one-separated planar set containing no unit equilateral triangle. Let H join pairs at distance <= L, with 1 <= L <= 1.01, and G be the spanning subgraph of strictly nonunit H edges. Call a vertex good if it has six cyclically ordered H neighbors and every consecutive pair of them is joined in H (a full wheel); let b count vertices not known to be good. Let F be the number of triangles of H and m the maximum matching size of G. Then

    2(n-2m) <= 3(6m-F) + 10b,
    m >= (4n-8b)/11.                                      (1)

The first inequality is slightly stronger when the triangle count F is larger than 2(n-b). Here good vertices have exactly six H neighbors by the degree-six bound. The previous geometric lemmas establish that H is straight-line plane, each triangle is an empty face, and for any subset of k>=2 vertices at most 3k-4 triangles have two or more vertices in that subset. Each H edge is in at most two triangles; each good vertex is incident to six triangles, including two distinct triangles on every radial edge. These are the precise prior inputs.

## Two metric wheel constraints
(a) A good vertex cannot have all six radial edges of length one: all cyclic gaps are at least pi/3 by separation and so all six equal pi/3, giving unit triangles. (For a cyclic gap, the smaller angle between rays is at least pi/3; the gap itself is therefore at least pi/3.)
(b) A good vertex cannot have all six rim edges of length one. Each consecutive gap theta is the angle of an empty triangle at the center, hence < pi. Alternatively the full wheel and its planar embedding force this. If adjacent radii are r,s>=1, then cos theta=(r^2+s^2-1)/(2rs)>=1/2, because r^2+s^2-rs=(r-s)^2+rs>=1. All gaps are <=pi/3, so equality holds for all, forcing r=s=1. Thus every good vertex has a nonunit rim edge as well as a nonunit radial edge.

## Separator slack
Use Tutte–Berge to choose S with m=s+sum_C floor(|C|/2), s=|S|, C the components of G-S. Let I be the set of singleton components, t=|I|, and o,e the counts of odd nonsingleton and even components, respectively. Then n-2m=t+o-s. Let b_S and b_I count nongood vertices in S and I, so b_S+b_I<=b.

For each triangle f, let a_f=|f intersect S|, c_f=1 if f contains a G edge outside S, and c_f=0 otherwise. Every triangle has a G edge, so a_f+c_f>=1. At most one component outside S can contain an edge of f. Put W=sum_f(a_f+c_f-1). Summing the hull-incidence bound 3|C|-4 over nonsingleton components gives

    F+W = sum_f a_f + sum_f c_f <= 6m-o-4e,
    W+o+4e <= d := 6m-F.                                  (2)

We show s-b_S<=W. For each f with a_f>=1, allocate its nonnegative slack a_f+c_f-1 equally to its S vertices. A good S vertex p with an H neighbor q in S receives at least 1/2 from each of the two faces on pq (a_f>=2), hence at least one in total. If p has no S neighbor, its nonunit rim edge (b) is outside S, so its triangle with p has a_f=c_f=1 and allocates one to p. All other allocations are nonnegative. This proves the claim without any assumptions on G being bipartite.

## Weighted singleton adjacency
Every good u in I has an H neighbor in S, since (a) gives a G neighbor, which cannot be outside S. Write k(u) for the number of H neighbors of u in S. Assign weight 1/k(u) to each incident pair (u,p) with p in S; bad singleton vertices assign no weight. The total weight is t-b_I.

If a good singleton u has an H neighbor v in I, the two distinct triangles on uv must each have their third vertex in S: otherwise neither singleton could have a G edge in that triangle. Therefore k(u)>=2. This holds even when v is bad. Also a good singleton adjacent to two known S vertices has weight at most 1/2.

Fix a good p in S. In its cyclic wheel mark the neighbors in I. There cannot be six marked neighbors, by (b): edges between two singleton vertices outside S are unit. If a marked neighbor is good and adjacent along the rim to another marked neighbor, its weight at p is at most 1/2 by the preceding paragraph. Nongood marked neighbors contribute zero. An isolated marked neighbor contributes at most one. Analyze the number j of marks:
* j<=2: total <=2.
* j=3: if there is a consecutive pair, total <=2. Otherwise the marks alternate. If none of the three unmarked neighbors lies in S then all rim edges have a singleton endpoint and neither endpoint in S, so all are unit, contrary to (b). Some unmarked neighbor lies in S and its two flanking marked neighbors then each have weight <=1/2 (or zero), giving total <=2.
* j=4: at most one isolated mark, giving total <=5/2.
* j=5: no isolated mark, giving total <=5/2.
Thus each good p in S receives at most 5/2. Every bad p receives at most six by the degree bound. Consequently

    t-b_I <= (5/2)(s-b_S)+6 b_S,
    n-2m <= (3/2)s+(7/2)b_S+b_I+o
          <= (3/2)W+5b_S+b_I+o
          <= (3/2)d+5b.

Here the second step uses the slack allocation and the third uses (2) and b_S+b_I<=b. This proves the first inequality of (1). Since six triangles surround every good vertex, F>=2(n-b), proving the second. All arguments apply to the actual original vertices.

## Original optimizer consequence
In the prior Voronoi-wheel theorem for every globally minimizing original n-point configuration of diameter D, take 0<eps<=1/1200, L=1+12eps. It supplies b<=27(D+1/sqrt(3))/eps and n>=pi D^2/(2sqrt(3)). Thus a triangle-free original optimizer has a matching of nonunit edges in (1,L] with

    m >= [4n-216(D+1/sqrt(3))/eps]/11.

In the regime eps->0, D eps->infinity, this is 4n/11-o(n), strictly better than n/3-o(n). For eps=1000/D and D>=1,200,000 the prior improved constants give b<n/25. Hence m>(4-8/25)n/11=92n/275>n/3. The squared rational distances on this matching have reduced denominator at least D^2/(24000D+144000000), exactly as in the prior wider-window result. Removing at most floor(92n/275) sites cannot hit every such edge. This does not strengthen the original narrow 8/D denominator window.

## Scope and remaining obligation
This uses global optimality only through the earlier Voronoi deficit; there is no asserted strict shortening or new optimizer. It excludes saturation of the abstract one-third matching barrier by realizable lengths, but gives no contradiction to the existence of triangle-free global optimizers. Need a genuine global argument forcing exact unit lengths or a diameter decrease. The root and the Lean formalization of this new geometric argument are open. No official submission.
