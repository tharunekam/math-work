# Punctured support separators and linear reference-support treewidth

This is an auxiliary deterministic restriction for the still-open Erdős 165 root. It strengthens the outside-only resilience in SupportConnectivity.md by permitting removal of reference vertices. No priority or prize-solution claim is made. The tree-decomposition centroid argument is standard; the finite comparison below is the specific use of deletion-criticality.

## Exact finite puncture profile

Let H be a finite triangle-free graph of independence number a and order n, S a maximum independent set, and P the full bipartite support graph on V(H), containing exactly the H-edges between S and V(H) minus S. Write U(k) for any nondecreasing universal order envelope at independence number at most k, U(0)=0, and delta_s for the minimum order of a deletion reducing independence number by at least s. Let Z be any set of z deleted vertices, r=|Z intersect S|. Partition V(H) minus Z into A,B with no P-edges between A and B. Set s=|A intersect S|, t=|B intersect S|, so s+t+r=a. Actual H-edges between nonreference vertices of A and B are permitted.

Every independent set in A can be extended by S intersect B: these reference vertices are independent, disjoint from A, and have no H-edges to A (all such cross edges would be in P). Hence alpha(H[A])<=a-t=s+r. Symmetrically alpha(H[B])<=a-s=t+r. Deleting A union Z leaves B, so
    delta_s <= |A|+z <= U(s+r)+z.
Symmetrically delta_t<=U(t+r)+z. These inequalities hold without deletion-criticality. In particular under (DC), using D_a(s)=f(a)-f(a-s),
    z >= D_a(s)-U(s+r),     z >= D_a(t)-U(t+r).       (1)

The finite Lean candidate ReferenceSeparator.lean proves the anticomplete reference rank bound and the finite deletion comparison (1), without assuming triangle-freeness beyond the supplied envelope. The exact partition count is represented by the weaker arithmetic premise a<=s+t+r.

If R=Z intersect S, every surviving outside vertex whose support is contained in R is isolated in P-Z. Let L be the set of those vertices. Every independent set in H[R union L] can be extended by S minus R, so its rank is at most r and |L|<=U(r)-r. This bound uses the original graph, including its actual outside-outside edges.

## Small punctures leave a giant support component

Assume the setting of CriticalSubgraph.md: fixed c>1/2, f(a)=c a^2/log(a) for a>=3, increasing extension for smaller a, a->infinity, n>=f(a), and (DC). Set F=a^2/log(a). The known Shearer upper coefficient gives U(k)<=(1+o(1))k^2/log(k) as k->infinity and n=O(F); bounded k have bounded U(k). Use the same uniform envelope and derivative estimates as CriticalCutExpansion.md.

Suppose r=o(a) and z=o(F). In any P-Z cut with s<=t we have s<=a/2. If s/a stays bounded away from zero on a subsequence, pass to a further subsequence s/a->x in (0,1/2]. Then (1) divided by F gives
    0 >= c(2x-x^2)-x^2 = x(2c-(c+1)x)>0,
a contradiction. Thus s=o(a) uniformly for every such cut. The reference weight of the surviving vertices is a-r=(1-o(1))a. If no component had reference weight a-o(a), a subsequence would have all component weights at most (1-epsilon)a for fixed epsilon>0. Either choose a component of weight bounded between positive fractions of a, or accumulate smaller components until reaching a positive fraction with complement also of positive fraction. This constructs a forbidden cut. Consequently one component contains a-o(a) reference vertices. Grouping its complement into a side with s=o(a) gives rank at most s+r=o(a), and order at most U(s+r)=o(F). Since z=o(F) and n>=cF, the giant support component has n-o(n) vertices. The support graph result is stronger than connectivity in H alone: it ignores all outside-outside edges.

A quantitative small-side consequence of (1) is
    s <= (z+U(2r)) log(a)/((2c-o(1))a)                (2)
for any cut oriented with s<=t, in the same regime. For s=0 it is immediate. Otherwise s=o(a); U(s+r)<=U(2s)+U(2r) by monotonicity and max(s,r)>= (s+r)/2. Uniformly for 1<=s=o(a), U(2s)=o(a s/log(a)): bounded s are immediate; s<=sqrt(a) use the elementary quadratic envelope or the established asymptotic upper envelope; for larger s use log(s)>=log(a)/2 and s/a->0. The derivative estimate gives D_a(s)=(2c+o(1))a s/log(a). Rearranging (1) proves (2).

In particular if r=o(sqrt(a)) and z<=(2c-eta)a/log(a) for fixed 0<eta<2c, then U(2r)=o(a/log(a)). To verify uniformity, for r<=a^(1/4) the elementary quadratic envelope suffices; otherwise log(r)>=log(a)/4 and r^2/a->0. Equation (2) implies s<=1-eta/(2c)+o(1), so s=0 for every oriented cut. All surviving reference vertices lie in one support component. All remaining vertices outside that component are isolated (every support edge would lead to a reference vertex) and number at most U(r)-r. This extends the earlier outside-only threshold to o(sqrt(a)) arbitrarily removed reference vertices.

## A linear treewidth obstruction

Let beta=2/sqrt(3)-1, about 0.1547. For every fixed eta in (0,beta), no set Z of size <=(beta-eta)a can be a balanced separator of P with respect to unit weights on S and zero weights outside S, where balanced means every surviving component contains at most a/2 reference vertices.

Indeed write y=r/a<=beta-eta. Since y<1/4, the surviving reference weight W=a-r has a/2<=2W/3. If some component has weight between W/3 and 2W/3, choose it; otherwise accumulate components of weight below W/3 until reaching W/3, with total at most 2W/3. Thus after taking the smaller-reference-weight side of that cut, x=s/a satisfies (1-y)/3<=x<=(1-y)/2. The envelope and D_a(s) estimates are uniform on this compact range (s/a bounded away from zero, s+r<=a). As z=O(a)=o(F), (1) would require
    c(2x-x^2)-(x+y)^2 <= o(1).
For c>=1/2 the left side is at least
    g(x,y)=x(1-2y)-(3/2)x^2-y^2.
For fixed y this is concave in x, so its minimum on the indicated interval is at an endpoint. The two endpoint values are respectively (1-4y-3y^2)/6 and (1-6y-3y^2)/8. Both are strictly positive uniformly for 0<=y<=beta-eta, since beta is the positive root of 1-6y-3y^2. This is a contradiction.

For completeness, a graph of treewidth w has a separator of at most w+1 vertices balanced with respect to any nonnegative vertex weights. In a tree decomposition, assign each vertex's weight to a single bag containing it. A finite weighted tree has a centroid node whose deletion leaves tree components of weight at most half the total (walk towards a component of more than half until none remains). Delete the centroid bag from the graph. Every surviving vertex's bags lie in one component of the decomposition tree after deleting the centroid, by the connected-bags property; endpoints of an edge share a bag, so a surviving graph component is confined to one tree component. Its weight is at most half the total. Apply this to the weights on S. The preceding obstruction therefore proves
    liminf tw(P)/a >= 2/sqrt(3)-1.
Also tw(P)<=a: use bags S plus one outside vertex, with any tree joining those bags (or the single bag S if no outside vertex exists). Hence the support graph itself must have treewidth Theta(a) in every hypothetical deletion-critical counterexample, uniformly over every maximum reference S. A bounded-treewidth or sublinear-treewidth approach to the internal support graph cannot apply to this class without an additional structural theorem.

This is not an upper bound on n or an asymptotic equivalent. The exact root remains open. The next mathematical question is whether the necessary linear support treewidth and triangle-free outside-edge constraints jointly force a sharper bound, or whether known lower constructions realize these profiles.

## Independent finite check

reference-separator-audit.js compares two algorithms on every labelled triangle-free graph of order at most six, including the empty graph. One computes ranks by a vertex deletion recurrence and enumerates unions of connected components of the punctured support graph; the other computes ranks by independent-subset enumeration and exhaustively checks all oriented partitions directly. Both compute deletion profiles from exact rank tables and test both directions of the separator inequality using the elementary order envelope k(k+3)/2. The test also audits the isolated-support rank bound. The two outputs agree exactly: 6,229 graphs, 15,226 maximum sets, 946,703 punctures, 4,004,646 oriented cuts, 8,009,292 rank checks, 8,009,292 deletion checks, 8,009,292 envelope checks and 946,703 isolated-support checks. These finite tests do not certify the asymptotic estimates or the Lean code. The pinned research-module compilation is a separate requirement; no OMA.solution or official checker verdict for the root exists.
