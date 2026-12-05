# Multiplicity switching and robust constrained independent sets

Generation 12, Erdős 165. Auxiliary rank-extremal obstruction, not an asymptotic solution or literature-priority claim. This is a different operation from adding disjointness edges on an independent puncture: clone an arbitrary induced subgraph (including its edges) while deleting a set outside it. In an edge-maximal triangle-free graph, distinct vertices of an independent puncture already have intersecting neighborhoods, so the unmodified puncture-disjointness graph in the preceding note is empty. The following operation does not require such missing edges.

## Weighted replacement witness

Let H be triangle-free on n vertices of independence number a, and M(a)=R(3,a+1)-1. Let s=M(a)-n. Choose disjoint subsets X,Y of vertices and arbitrary nonnegative integer multiplicities w(x) on X. Delete Y. In addition to every surviving original vertex, introduce w(x) extra false twins of x for each x in X. Between copies of distinct originals put all edges exactly when their originals are adjacent in H. Copies of the same original are mutually nonadjacent. Every triangle in the resulting graph would project to a triangle of H (adjacent copies have distinct originals); hence this graph is triangle-free. It has n-|Y|+sum_X w vertices.

If sum_X w > |Y|+s, extremality of the order envelope forces an independent set of more than a vertices in the new graph. Project it to its set I of distinct original vertices. Then I is independent in H-Y and

    |I| + sum_{x in I intersect X} w(x) >= a+1.          (1)

Indeed each original contributes at most one old vertex and w(x) additional copies. Conversely every such I lifts to an independent set of exactly that size, by taking every copy. This also proves the exact weighted rank formula for the replacement graph. If the weighted independent rank on X is at most d (every independent J in H[X] has sum_J w <= d), (1) implies |I| >= a-d+1, with at least one positively weighted vertex in I. No condition on the neighborhoods of vertices in X is needed.

For unit multiplicity, if |X|>|Y|+s, there exists an independent I avoiding ALL of Y with |I intersect X| >= a+1-|I|. In particular when alpha(H[X])<=r this is an (r-1)-near-maximum independent set meeting X. For a rank-extremal H the slack s vanishes.

## Edge-conditioned transversal obstruction

Let uv be any edge and Y disjoint from its endpoints. Duplicate each endpoint t times. The weighted independent rank of the two-vertex graph is t, since an independent set cannot use both endpoints. If 2t>|Y|+s, (1) supplies an independent set avoiding Y, containing exactly one endpoint, of size at least a-t+1. With t=floor((|Y|+s)/2)+1, the loss from a is at most floor((|Y|+s)/2).

Equivalently, in a rank-extremal graph, any set Y disjoint from uv that meets EVERY independent set of size at least a-g containing an endpoint must have size at least 2(g+1), for 0<=g<a. In particular for each edge and each third vertex w there is a MAXIMUM independent set containing an endpoint and avoiding w. The intersection, outside the edge, of all maximum independent sets meeting that edge is empty. These are constraints on conditioned near-maximum families; ordinary exact independent avoidance alone does not give the simultaneous requirement of meeting an edge. They do not assert that both endpoint-specific families have this property.

## General integer-capacity obstruction

For a nonempty X define C_d(X) to be the maximum sum of nonnegative integer vertex weights on X subject to every independent subset having weight <=d. This is finite because singleton independent sets bound every weight by d. If Y is disjoint from X and hits every independent set meeting X of size >=a-g, then

    |Y| + s >= C_{g+1}(X).

Otherwise choose maximizing weights and apply (1). In particular, for any graph X of rank r>=1, uniform weight floor((g+1)/r) proves the explicit lower bound

    |Y| + s >= |X| floor((g+1)/r).

There is also a fractional version of the capacity parameter: relaxing integer weights to nonnegative real weights with independent sums <=1 has optimum chi_f(H[X]) by finite linear-programming duality. Scaling an optimal fractional vector by d and rounding down coordinatewise preserves every cap, so

    d chi_f(H[X]) - |X| <= C_d(X) <= d chi_f(H[X]).

Thus the conditioned-transversal obstruction can exploit high fractional chromatic number in a chosen X, not just pairwise-disjoint blocker neighborhoods. The estimates are finite and apply to all rank-extremal witnesses, including the deletion-critical choice in RankExtremalGrafting.md.

## Remaining research gap

No bound here forces a small conditioned transversal Y. To reach coefficient 1/2 would require an independent construction of such a transversal (or another contradiction) on the deletion-critical sequence. The result neither changes the known asymptotic bounds nor provides the OMA.answer. The one-copy and arbitrary-multiplicity projection witnesses, with the weighted-rank consequence, are implemented as standalone finite Lean candidates. The order-envelope hypothesis is restricted to the finite cloned sum type and follows from extremality, rather than assuming the Ramsey conclusion. Numerical regression is not a proof. No filing is authorized for these auxiliary results.
