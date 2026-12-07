# Vertex-local forcing decisions: a sufficient ground-witness construction

This is a supporting ZFC theorem, not a proof of the root. It strengthens the preceding global linkedness reflection in ForcingReflection.md by moving the decisions to vertices. No finite-certificate files are modified.

## Countable lifts

Suppose G,H are simple graphs and there are maps f_n: V(G) -> V(H), n in N, such that every edge xy of G has some n for which f_n(x)f_n(y) is an edge of H. If H has a countable triangle-free edge cover (H_j), then the edge sets

    E(G) intersect f_n^{-1}(E(H_j))

for pairs (n,j) form a countable triangle-free cover of G. Indeed a triangle in any one set maps to a triangle in H_j (adjacency ensures the three images are distinct). Every edge belongs to one set by the hypothesis. The maps need not be injective or graph homomorphisms on all of G. This argument works for K_r-free edge covers too.

## Conditional descent without sigma-linkedness

Let P be a forcing, p a condition, V a ground-model set, and dot G a name such that p forces dot G to be a K4-free graph on V which resists every countable triangle-free edge cover. Assume that any four pairwise compatible conditions below p have a common extension (the condition also permits repetitions).

Assume additionally that p forces the existence of a family q_(v,n), v in V, n in N, of conditions in the generic filter below p, with the following property: for every edge uv of dot G there is n such that every common extension of q_(u,n) and q_(v,n) forces uv to be an edge of dot G.

In the ground model form H with vertices (v,q), v in V and q <= p. Join (u,q) and (v,r) exactly when u != v, q and r are compatible, and every common extension of q and r forces uv to be an edge. This definition uses only the ground forcing relation, not a generic object.

If H has a K4 then the four first coordinates are distinct, and the four conditions are pairwise compatible. A common extension forces all six edges of a K4 in dot G, a contradiction. Thus H is K4-free in the ground model.

Suppose H admits a countable triangle-free cover in the ground model. That same cover remains triangle-free and covers H in any generic extension: the vertex and edge sets are ground sets, and triangles are finite tuples of ground vertices. In the extension containing p take f_n(v)=(v,q_(v,n)). The decision property makes these countable lifts as above. Pulling back the cover contradicts the forced Ramsey property. Thus H is a ground-model witness to Erdos 595. In particular it is infinite, since every finite graph has a finite triangle-free edge cover.

The existence of the decision family is a substantive additional hypothesis; merely assigning a condition to each edge does not establish it. Nor does the chain condition imply four-way compatibility.

## Arbitrarily large Cohen products

Let P consist of finite partial functions I -> 2, ordered by reverse inclusion. Any finite pairwise compatible family has its union as a common extension, independently of the size of I. For S contained in I, let P_S be the coordinate subforcing on S.

Suppose p forces a graph on a ground set V to be K4-free and to resist countable triangle-free covers. Assign a ground countable coordinate set S_v to each vertex v. Assume that the Boolean value of each edge uv belongs to the canonical complete subalgebra for P_(S_u union S_v). Under this precise support hypothesis the conditional descent theorem applies.

Work in a generic extension containing p and consider an actual edge uv. Write S = S_u union S_v and express the edge Boolean value as b_uv = i_S(b_uv^S), where i_S is the complete coordinate embedding. In this paragraph a P_S-condition d forcing the edge means that its Boolean value satisfies [d] <= b_uv^S. The projected generic on S contains b_uv^S. By the forcing theorem for P_S, some finite condition d in that generic lies below b_uv^S. Its image under i_S therefore forces the original edge in P.

The same implication can be seen directly from the product factorization. Choose a condition t in the full generic forcing the edge. The Boolean value of its restriction to S lies below b_uv^S. Indeed, any strengthening of that restriction forcing the negation could be combined with t restricted to I minus S. The resulting condition would extend t and force both statements. Thus a finite positive decision is supplied by the coordinate support assumption.

In the extension choose q_(v,n) to be p united with the generic assignment on the first n coordinates in a fixed ground enumeration of S_v. Use the entire set after a finite enumeration ends. These are conditions in the generic filter below p. For each edge choose n large enough to include every coordinate of d that lies in S_u in the u-enumeration and every coordinate of d that lies in S_v in the v-enumeration. Every common extension of q_(u,n) and q_(v,n) extends d, hence forces the edge. The ground graph H from the preceding theorem is therefore a witness to Erdos 595.

Ground-coded Borel edge predicates on these countable supports also satisfy the hypothesis. Their Boolean values belong to the corresponding Cohen algebra. The required finite forcing decision follows from genericity and the Boolean interpretation. Standard accounts give the complete coordinate embedding and the Borel Boolean-value identity. [Milovich, Section 1.7, printed p. 24](https://dkmj.org/academic/thesis.pdf#page=31) [Wroclaw Forcing Notes, Proposition 6.1](https://www.math.uni.wroc.pl/~pborod/forcing/Forcing-notes-2023.pdf#page=21)

The earlier draft imposed an additional finite-decision assumption and described Borel or Boolean support as insufficient. The coordinate-subalgebra formulation above supplies the finite decisions by the forcing theorem. The countable support assigned to each vertex remains a substantive hypothesis. An arbitrary graph name only gives countable supports for individual edges, and their union over all edges incident to a vertex may be uncountable.

## Why the actual Shelah forcing does not immediately qualify

The particular forcing in Sh289 Lemma 5.1 has conditions given by K4-free graphs on increasing tuples from domains of size < lambda; extension preserves the induced graph. Below any condition choose four mutually interleaving tuples on fresh pairwise disjoint supports. For each of the four triples add only the triangle on that triple's tuples to the old condition, with all other new edges absent. Each individual condition is K4-free. Any two agree on their common induced domain and can be extended together by adding the union of their triangle edges (a diamond, not a K4), with other new edges absent. The four conditions together would force all six edges, which is forbidden. Thus even below an arbitrary initial condition this forcing lacks the four-way compatibility property. This argument relies on the same induced-extension and interleaving rules audited in ForcingReflection.md; it is not a disproof of the consistency result.

## Remaining obligation

Find a forced Ramsey graph with four-way-compatible decisions and the vertex-local decision property, or construct the corresponding ground graph directly. For arbitrary Cohen products, countable vertex supports for the edge Boolean values suffice. Such a construction would settle the full root; none is supplied here. The pullback lemma and conditional extraction proof are written mathematics only, not pinned Lean verification. The finite numerical certificate and graph theorem work remain independent.
