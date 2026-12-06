# Coverage of the heavy ten-vertex donor polytope

For the 17-edge graph with key 735071281600, let the coordinates of a real vector $x$ be nonnegative, sum to one, and give weight at most 2/5 to each independent set. Then $x$ belongs to the convex hull of the ten normalized vertices of an original simplex listed in `../triangulation.json`. The routing is valid on proper faces and intersections of faces. The published graph, 78 vertices, triangulation and earlier coning construction came from the W160 ten-vertex project. This packet supplies exact positive facet representations, an auditable route to the literal historical cell identifiers, and an elementary proof that the descent covers every feasible real point.

## Half-spaces and face spans

Write the 24 rows as linear functionals. The first ten give coordinate nonnegativity. The other fourteen take coefficient −3 on a maximal independent set and 2 outside it, so their nonnegativity says its weight is at most 2/5. The replay enumerates all 1,024 vertex subsets of the original graph to identify these fourteen sets. All scaled stored vertices have coordinate sum 60 and satisfy every inequality. Write $v_i$ for the corresponding vertex divided by 60.

At a node of depth $d$, an active list of $d$ independent constraint rows vanishes on all its face vertices. The replay verifies by integer elimination that those vertex vectors span a space of dimension $10-d$. Thus their span is the entire real nullspace of the active rows. On this space every original constraint $h$ has an exact representation

$D h = \sum_j b_j g_j.$

Here $D$ is a positive integer and each $b_j$ is a positive integer. Each $g_j$ is one of the original face inequalities. The empty sum denotes an identically zero restriction. The checker verifies each equality on all face vertices with integer arithmetic. Verifying it on the spanning vectors proves it on the entire space.

## Descent for an arbitrary real point

Suppose $x$ satisfies the active equalities and original inequalities at a nonterminal node. Let $a$ be the normalized vertex at its apex. If $x=a$, choose any terminal below the node. Its simplex includes $a$. Otherwise consider the finite set of original constraints with $h(a)>0$ and take the minimum of $h(x)/h(a)$, denoted by λ. There is a coordinate $i$ with $x_i<a_i$ because both vectors have sum one. The corresponding coordinate constraint is eligible. Hence $0≤λ<1$. The normalized point $y=(x-λa)/(1-λ)$ remains feasible. An inequality with zero value on $a$ stays nonnegative, and an inequality positive on $a$ stays nonnegative by the minimum-ratio choice. The active equalities persist. A minimizing $h$ now vanishes on $y$.

For each eligible $h$, the finite certificate provides an outgoing child constraint $g_j$ occurring with positive coefficient in its representation and satisfying $g_j(a)>0$. At $y$ the positive combination vanishes. Each summand is nonnegative, so $g_j(y)=0$. Descend with $y$ to that child. One additional independent row is now active. The identity $x=λa+(1-λ)y$ extends any child convex representation to the current simplex. A zero coefficient is legitimate, including for a point already on the chosen face.

At depth nine the active nullspace is one dimensional. Its unique normalized point is the listed vertex. The terminal path contains ten distinct vertices and the replay compares it directly with the historical simplex indexed at that leaf. All identifiers from 0 through 1005 occur exactly once.

## Conditional sparse-half aggregation

If each of these 1,006 simplex identifiers carries a proof that every convex combination of its normalized vertices admits a feasible half of the specified cost, the routing theorem transports that conclusion to every feasible $x$ above. The checked finite geometry is complete. The separate donor index bound in `bindings.json` contains 964 computational simplex certificates, with an earlier source-bound native baseline of 933. These counts are snapshots for traceability. The geometry alone adds no sparse-half simplex.

Run `node replay.mjs` from any directory by supplying the path to this entry point. The replay checks every row factor and all terminal bindings. Its additional rational test reconstructs convex coefficients for each of the 78 original vertices and all 1,006 simplex barycenters, including 470 steps with a zero coefficient. These examples exercise the rational implementation. Coverage for irrational real inputs follows from the finite-span identities and descent proved above.

The optional `rediscover.mjs` rebuilds the coning tree and all factor tables from the original polytope and triangulation. Its floating-point support selection proposes candidates. Exact positive integer equalities certify the resulting factors, and the standalone replay consumes only the retained integer data.
