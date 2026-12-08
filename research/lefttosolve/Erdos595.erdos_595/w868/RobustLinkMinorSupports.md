# Robust link-minor supports via random thinning

Written ZFC supporting result, 2026-12-08. This extends AllCentreVertexSeparators.md, but is not a construction of a witness and is not Lean-verified or independently reviewed.

## 1. General finite-pattern erosion

Let G be any simple graph, S any family of its triangular faces, and L_x(A) the link at x of a subfamily A of S. A splitter is a countable edge colouring with no monochromatic face of S. At each vertex x independently choose a collection P_x of nonempty finite simple graphs, each with at least one edge and no isolated vertices, and a finite nonnegative constant c_x such that every finite graph with no subgraph isomorphic to any member of P_x has at most c_x times its number of vertices edges. Copies are not required to be induced. Choose also finite nonnegative integers r_x and s_x.

Say that a face xyz is robust at x in A if for every set Z of at most r_x link vertices other than y,z and every set D of at most s_x link edges other than yz, there is a copy of a member of P_x in L_x(A) - Z - D containing the EDGE yz. A finite pattern containing yz must use that edge, not just its endpoints. When A is infinite the forbidden sets and the pattern are still finite. Robustness is monotone in A, by restricting any forbidden sets to the old link and using the old witness.

At successor stages delete all faces that are not robust at any one of their three centres, or have an edge in a nonempty finite book. At limit stages intersect. This decreasing process stabilizes before a set-sized successor cardinal and its stationary family is the greatest subfamily with all the stated properties. The stationary family is splittable if and only if S is splittable.

The important point is that this works with different P_x, r_x, s_x at every vertex, no global uniform bound, and with arbitrarily large host cardinality. The proof follows.

## 2. Random-thinning density lemma

Tag each deleted face, at its deletion stage, with one responsible edge or one responsible centre. At an edge e only finitely many faces can ever be tagged: the first nonempty finite book is deleted altogether. Let d'(e) be the number tagged there. For each centre-tagged face xyz choose its witnessing blocker (Z_{yz},D_{yz}) of size <=r_x and <=s_x, respectively, at that stage. Thus no allowed pattern using yz exists in the then-current link after those deletions.

Fix x. Let B_x be the graph of centre-x tagged opposite edges, each carrying its first deletion ordinal and its blockers. We prove that for each finite W of link vertices the induced B=B_x[W] has at most C_x |W| edges, with the integer C_x=c_x * 2^(r_x+s_x+2).

Independently retain each vertex of W with probability 1/2 and mark each edge of B with probability 1/2. Form a graph J on the retained vertices, keeping an edge uv of B exactly when:
- both endpoints are retained and the edge is marked;
- no vertex of Z_{uv} intersect W is retained;
- no edge of D_{uv} intersect E(B) is marked.

The endpoints are not in Z_{uv}, and uv is not in D_{uv}. Hence the independent probability of keeping uv is at least 2^(-r_x-s_x-3). Therefore E|E(J)| >= 2^(-r_x-s_x-3)|E(B)|.

For every outcome, J has no copy of any member of P_x. Otherwise take, among the edges of a finite copy, an edge uv with earliest deletion ordinal. At that deletion stage all the copy's edges were still present (including ties, since deletion is simultaneous). The copy avoids Z_{uv} since all its vertices are retained, and avoids D_{uv} since all its edges are marked. It contradicts the blocker witnessing nonrobustness of uv. Thus |E(J)| <= c_x |V(J)| for every outcome. Taking expectations gives E|E(J)| <= c_x |W|/2. Combining the two bounds gives exactly the stated C_x.

This uses only a finite probability space for each W. No infinite probability space, countable product of palettes, common blocker choice across different stages, or probabilistic assumption on G is required.

## 3. Splitting, compactness, and finite robust cores

Use the endpoint-overlap argument of AllCentreLinkCuts.md, Section 1. A centre-x tag imposes a conflict between xy and xz. An edge-e tag imposes a conflict between e and one of the other two edges of the triangle. The conflict graph has graph edges of G as vertices. Label graph edge xy by n=C_x+C_y+d'(xy). In any finite subset of a label class, vertex-centred conflicts are bounded by the sum of C_x over the endpoints of the participating edges, and edge-centred conflicts by the sum of their d' counts. Therefore every induced finite conflict graph in class n has at most n times its number of vertices edges. Finite degeneracy gives a (2n+1)-colouring and compactness extends this to each entire label class. Combine the label n and its proper colour. This splits all deleted faces. Pair this colour with a splitter of the stationary family to split S. Restriction gives the converse.

For the finite version replace the nonempty finite-book rule by a book of size <= d(e), where d(e) is an arbitrary prescribed finite threshold at e. One may additionally use the bounded vertex-separator rule in AllCentreVertexSeparators.md: allow two kinds of centre tag, one for the new pattern blocker and one for the old alternate-path blocker. Their respective hereditary density bounds add. More generally, finitely many pattern tests per vertex, with a possibly different finite number at each vertex, can be used simultaneously by allowing a separate tag kind for each. The sum of their finite bounds is still finite at each centre. At each face there are only finitely many allowable tag choices.

Suppose every finite subfamily of S peels to empty under these combined rules. Each such family has a tag assignment with at most d(e) edge tags at e, the bound C_x|W| for each new-pattern tag kind, and the earlier hereditary bound for the optional separator tag kind. All these requirements are finite-obstruction conditions on the tags: a violation of a bound for a finite W is witnessed by finitely many faces. Compactness of the product of the finite per-face tag choice sets gives an assignment for all of S. The endpoint-overlap argument splits S. Contrapositively, nonsplittable S has a finite nonempty stationary family A with every prescribed robust pattern condition at all three centres of every face, all optional alternate-path requirements, and book sizes > d(e) at every represented edge.

For a hypothetical Erdős 595 witness, any countable edge colouring has a nonsplittable single colour graph, since otherwise the original colour and its countable safe refinement would give a countable safe cover. Apply the theorem within that same colour graph. As in the earlier notes, continuum-successor many vertex-disjoint copies of finite such configurations can be packed: remove <= continuum vertices at any stage, splitting edges on that set using distinct binary real codes and all crossing edges by a single bipartite layer. The residual graph is still nonsplittable. This is a necessary condition, not a converse.

## 4. Concrete application: robust clique-minor supports

For integer t>=3 choose P_x to be the class of all finite edge-inclusion-minimal supports of a K_t minor, without isolated vertices. A finite support is allowed to be a non-induced subgraph; the protected edge must be one of its actual edges. A graph avoids every such support exactly when it has no K_t minor, since every minor model for the finite clique has a finite submodel, from which edges can be deleted until minimal.

For completeness a self-contained exponential extremal bound suffices. Put a_2=0 and a_t=2a_(t-1)+1 (so a_t=2^(t-2)-1). Every finite graph with more than a_t n edges has a K_t minor. Induct on t; the t=2 assertion is immediate. For t>=3, choose a graph of minimal vertex count among the minors of a counterexample that still exceed a_t n edges. If any edge uv has <= a_t-1 common neighbours, contracting uv and suppressing loops and parallel edges loses <=a_t edges and one vertex, leaving the strict density inequality intact, contradiction. Thus every edge has >=a_t common neighbours. Take a vertex v with a neighbour. The graph on N(v) has minimum degree >=a_t, so its number of edges is >=a_t |N(v)|/2 > a_(t-1)|N(v)|. By induction it has a K_(t-1) minor. Add v as a disjoint singleton branch set adjacent to all the others. This yields a K_t minor, contradiction. Equivalently the minimal-density minor argument can be applied directly to any graph exceeding the bound. Hence c_x=a_t is valid.

In particular every hypothetical witness has, in every countable edge colouring and for arbitrary per-vertex finite t>=3, r,s>=0 and arbitrary finite per-edge book thresholds, a finite monochromatic family where EVERY opposite link edge belongs to a finite minimal K_t-minor support even after deletion of any r other link vertices and s other link edges. This can hold simultaneously with the prior alternate-path conditions, and in continuum-successor many vertex-disjoint configurations. The statement is about bounded hitting sets for supports, not about a prescribed number of disjoint supports; no such packing assertion is made.

An immediate obstruction: if each vertex link of G excludes some finite clique minor (with the excluded size depending arbitrarily on the vertex), then every triangle is nonrobust at each centre for the associated t and r=s=0. Thus G has a countable triangle-free edge cover, even if the local treewidths or bounds are not uniform. More generally if iterated robust-minor/book erosion empties the triangle family, it is countably coverable.

## 5. Strict refinement of a prescribed vertex-separator core

Fix m>=2 and take an infinite tree T all of whose vertices have infinite degree (e.g. the tree of finite natural-number sequences). Replace each vertex by an independent m-set F_v, and each tree edge uv by all edges between F_u and F_v, obtaining a bipartite graph H. Join H to an infinite independent set C. The resulting tripartite graph G is K4-free and countably coverable. All its edges have infinite books: for H-edges the third vertex ranges over C; for edges ch, the third vertex ranges over the infinite neighbourhood N_H(h).

At a centre c in C the link is H. Every H-edge in a block K_(m,m) has m-1 internally vertex-disjoint alternate length-three paths, pairing the other m-1 vertices on each side. At a centre h in H the link is complete bipartite between C and N_H(h), so all its edges have arbitrarily many such paths. Consequently the entire triangle family is stationary under finite-book and separator tests for k(x)=m-2 at every centre.

But H has no K_(2m+1) minor. To see this, subdivide each edge of T once to obtain a bag tree: bags are F_v at original nodes and F_u union F_v at inserted nodes for edge uv. Each graph vertex belongs to a connected set of bags and every H-edge has both ends in a bag. For a finite connected branch set of a minor, the bags meeting it form a connected subtree. Adjacent branch sets have intersecting bag subtrees, and a finite pairwise intersecting collection of subtrees of a tree has common intersection (root the tree and choose among the subtrees the one with deepest nearest-to-root vertex; that vertex belongs to all). A clique minor with 2m+1 disjoint branch sets would require one bag meeting all of them, impossible since its size is <=2m. This also excludes infinite branch-set models of a finite clique by restricting to finite connected branch sets.

Choosing t(c)=2m+1 at centres c in C therefore deletes every face at the first stage. This exhibits a strict strengthening of the prescribed alternate-path core even in K4-free graphs with infinite books. It does not claim to distinguish the intersection over all finite separator thresholds from the intersection over all finite minor thresholds.

## 6. Boundary and next direction

The general finite-pattern test and its robust blockers yield a new sufficient cover criterion and necessary finite structure. They do not produce a single graph avoiding every countable safe colouring. The result uses no additional set-theoretic hypothesis. The finite contraction lemma, thinning estimate, compactness argument and strict example are written mathematics; no pinned Lean check or independent review is recorded. No registered original, official checker receipt, PR, or credit is claimed for this supporting result.
