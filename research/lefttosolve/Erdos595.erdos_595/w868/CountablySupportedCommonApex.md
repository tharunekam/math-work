# Countably supported common-apex closure at a cardinal-minimal witness

Written ZFC supporting result, 2026-12-09. This extends the finite-support closure in CardinalMinimalCommonApex.md under an explicit cardinal-arithmetic hypothesis. It is not a construction of the registered witness, is not independently reviewed, and has no Lean verdict. The earlier common-apex preprint cited there also announces a countable version in a restricted cardinal range; no novelty claim is made against its unread full text.

## 1. Hypotheses and statement

Let R be a designated triangle family on a graph with vertex set V of cardinality kappa, nonsplittable by countable edge colours, but with every induced restriction to fewer than kappa vertices splittable. As in CardinalMinimalCommonApex.md, partitioning vertices into at most continuum many splittable pieces would split R. Thus kappa>c and delta=cf(kappa)>c, where c=2^aleph0.

Assume additionally

    for every infinite lambda<kappa, lambda^aleph0<kappa.   (*)

This holds in particular at kappa=c^+, and whenever kappa is the successor of a cardinal lambda satisfying lambda^aleph0=lambda. It is not asserted at an arbitrary least witness cardinal.

Fix c<=mu<kappa and put theta=mu^+. Under (*) there is an uncountably chromatic designated link L_R(v,X) in a set X of size <kappa, such that for EVERY countable nonempty set F of its edges, the common designated apex set A_R(F) has at least theta members. If kappa is regular, one can instead obtain theta=kappa. Moreover the good-cut assertion below is stationary, even though the countable-support closure is not continuous at countable-cofinality limits.

## 2. Closure for countable supports

For a countable nonempty set F of unordered edges let A_R(F) consist of vertices making a designated triangle with every member of F. Say X is closed if it contains A_R(F) whenever F has endpoints in X and |A_R(F)|<=mu.

Given Y of size <kappa, set rho=(max(|Y|,mu))^aleph0. By (*) rho<kappa, rho^aleph0=rho, and rho>=c>=aleph1. Starting from Y, for omega_1 steps repeatedly add all apex sets of size <=mu for countable nonempty edge supports on the current set. There are at most rho such supports at any stage of size <=rho, and adding each apex set adds at most mu points. At limits take unions. Each stage, and the final union, has size <=rho; every countable subset of the final union is contained in some earlier stage because omega_1 is regular. Thus the final union is closed. The construction is monotone. Unions of increasing chains of closed sets at limit indices of uncountable cofinality are closed for the same countable-support reason.

For regular kappa one may instead close under A_R(F) of size <kappa. Each stage remains <kappa by (*), since there are fewer than kappa supports and regularity bounds their total apex-set size. The omega_1 union remains <kappa because kappa>c>=aleph1. Thus closure works with theta=kappa in this case.

If X is closed and v outside X, every countable nonempty edge set F of L_R(v,X) has v in A_R(F), so its apex set cannot be small. Hence |A_R(F)|>=theta.

## 3. Filtrations and the countable-cofinality gap

Take an increasing exhaustive sequence (X_alpha: alpha<delta) of closed sets of size <kappa, with X_alpha equal to the union of its predecessors whenever alpha is a limit of uncountable cofinality. At successors enlarge by a cofinal exhaustion of V and close; at limits of cofinality omega close the union of predecessors. At every stage the predecessor union has size <kappa by the definition of delta, and closure preserves that bound. Unlike finite-support closure, this sequence need not be continuous at limits of cofinality omega.

For an arbitrary club C in delta enumerate it increasingly and continuously as gamma_i (i<delta). Partition V by first occurrence in these sets: B_i=X_{gamma_i} minus Y_i, where Y_i=union_{j<i} X_{gamma_j}. Each B_i has size <kappa, including the extra vertices introduced at limit stages. For v in B_i, call v good if the designated link into Y_i is countably vertex-colourable. The good vertices induce a splittable family: within each B_i use its local avoiding edge colouring, across blocks use a disjoint palette and, for an edge to a later good vertex v, the colour of its earlier endpoint in a proper countable vertex colouring of the link into Y_i. A triangle with three different blocks has two differently coloured spokes at its latest vertex; a triangle with two blocks uses disjoint palettes; a triangle in one block is handled locally. Thus the complement of the good vertices induces a nonsplittable restriction, and has size kappa.

For every bad vertex v in B_i there is a j<i such that L_R(v,X_{gamma_j}) has uncountable chromatic number. At a successor i, take j=i-1. At a limit i of countable cofinality, if all earlier links were countably colourable, use a cofinal countable sequence of earlier sets and disjoint palettes on the successive difference pieces of their union; this would make the whole link into Y_i countably colourable. At a limit i of uncountable cofinality, continuity of the club enumeration implies cf(gamma_i)=cf(i)>omega, and cofinality of the earlier gamma_j in gamma_i implies Y_i=X_{gamma_i}; the block is empty. At i=0 the past is empty. This proves the assertion in all cases. In particular v is outside the earlier closed X_{gamma_j}, so all its countable nonempty link-edge subsets have >=theta apices.

Consequently the set of alpha<delta for which there is v outside X_alpha with uncountably chromatic designated link into X_alpha and the countable common-apex property meets every club. This is stronger than merely existence of one such link, and explicitly handles the failure of countable-support closure at countable-cofinality stages. The statement concerns the original designated family, not the induced restriction to the bad vertices.

## 4. Infinite-chromatic countable cores and disjoint packing

Suppose the host is a least-cardinality K4-free Erdős 595 witness and satisfies (*). In any countable edge colouring, one colour graph H is noncoverable; otherwise flatten the countable covers. Removing <kappa vertices leaves a noncoverable graph, using the small-set hypothesis and the bipartite crossing layer.

In any such residual apply the preceding theorem to its whole triangle family. From an uncountably chromatic link take, for every positive integer n, a finite subgraph of chromatic number >n (finite-colour compactness). Their union is a countable edge set F with countably infinitely many endpoints B, no isolated vertices, and chromatic number exactly aleph0. The common apex set of the entire F has size >=theta. Every such apex is adjacent in H to every vertex of B. The apices are independent even in the original graph, by K4-freeness and any edge of F. The induced graph H[B] is triangle-free (it has a common apex) and has infinite chromatic number. Thus the induced H on B together with any theta common apices is exactly the join of a countably infinite triangle-free infinite-chromatic graph and an independent theta-set. All its edges lie in the same original colour.

There are theta pairwise disjoint such cones in the same H. Enumerate theta core requests and theta individual apex requests per core in order type theta. Process the core request before any of its apex requests, inserting the single missing core request if needed. At each step xi<theta fewer than theta vertices have been used, since every core costs countably many and every apex one; theta>aleph0. For a new core delete all previously used vertices and choose a core with >=theta apices in that residual. Store its candidate set. For each apex request choose a still unused member of the stored set. This works even if theta is singular, because each initial segment has cardinal <theta, and multiplying an infinite cardinal by aleph0 does not increase it. Entire cones need not be chosen greedily.

This countable-core upgrade does not follow from the finite-support result alone. Nor does it prove that (*) holds at the least witness cardinal, or construct a noncoverable graph. The individual cones are countably coverable (one triangle-free core layer and one bipartite layer). These limitations are essential.
