# A ten-site classification for a field-essential dyadic class

Let a finite set of n≥10 distinct planar sites have a nonempty complete class of marked squared lengths x·4^k, with k integral. Suppose x is outside a real subfield containing all unmarked squared lengths. The threshold is sharp by the nine-site example in `essential-terminal-nine-site-sharpness.md`. The marked graph is a star or K₂,₂, together with isolated vertices. The second realization obtained by replacing x by its conjugate is, after a single Euclidean isometry, a common line reflection on one off-axis part. Each marked length occurs on at most two unordered pairs. This lowers 79 to 10 without any Ramsey-number input. It applies to arbitrary class length. The singleton threshold seven remains sharper for one level.

The same statement holds under an actual second injective planar realization fixing all unmarked squares and scaling the marks x·4^k by one h>0 with h≠1. This formulation uses no field-theoretic prerequisite. For a relatively irrational class on at least six sites the real-realization implication comes from the separate two-scale conjugate-plane result.

## A residue representation with at most four dimensions

Normalize the difference of the first and second squared-distance matrices by dividing by (h−1)x. The symmetric rational matrix M has entries 0 on the diagonal and unmarked pairs and 4^k on marked pairs. Anchor at one site 0. The centered matrix

    H_ij = (M_i0 + M_j0 − M_ij)/2

has rank at most four over ℚ: over ℝ it is a scalar multiple of a difference of two centered planar Gram matrices, each of rank ≤2, and ranks of rational matrices agree over these two fields. Every entry is integral at 3 since the denominators are powers of two. Reduction modulo 3 preserves the vanishing of every 5×5 minor. Every off-diagonal M-entry becomes exactly its mark bit, since 4≡1.

On the vector space with one basis vector for each non-anchor site, take the symmetric bilinear form with reduced matrix H and quotient by its radical. Map the anchor to zero and the other sites to the corresponding basis-vector images. This realizes all pairwise mark bits as Q(v_i−v_j) in a nondegenerate quadratic space of dimension at most four over F₃. The map may identify distinct physical sites. Repeated residues are independent vertices having identical marked neighbourhoods. Choose a marked pair, translate its first residue to zero, and use the difference of that pair as the first orthogonal basis vector; its square is 1. Diagonalize the perpendicular complement and add perpendicular +1 dimensions up to dimension four. Over F₃ any diagonal pair of −1's is congruent to two +1's by (u,v)↦(u+v,u−v). Thus the only two ambient forms needed are

    Q(x) = x₁² + x₂² + x₃² ± x₄²,

with the selected edge in both cases at 0 and (1,0,0,0). Orthogonality and basis changes preserve the norm data. Tree searches may freely permute or repeat physical labels.

## Three hereditary geometric tests

1. The marks contain no complete four-vertex graph. If four sites had all edges marked, their normalized original anchored planar Gram has size three and rank at most two. Its mod-three reduction would have diagonal 1, off diagonal 2, and determinant 2 modulo 3, a contradiction. This also proves the generalization in `essential-terminal-single-residue.md`.
2. No pair of vertices has three mutually frozen common marked neighbours. Align the congruent frozen triangle, even if it is collinear. Each marked neighbour y moves to y′, and every triangle vertex lies on the genuine Apollonius circle |a−y′|²=h|a−y|². Distinct neighbours y,z have distinct circle centres: equality would give y′−z′=h(y−z), whose squared ratio h² is neither 1 nor h. Two distinct circles cannot share all three triangle sites.
3. For any frozen pair a,b, the marked graph on sites frozen to both is complete bipartite plus isolated vertices, with an empty marked graph allowed. Align a,b. Such a site stays put or moves to its mirror in the line ab. Of the off-axis sites in this set, mark status is exactly whether their two reflection choices differ; all on-axis sites are isolated. This condition applies on every induced subset of the original graph.

If at least three sites represent one residue, their marked neighbours number at most one by test 2. If there are none, the three are global isolates, and aligning two of them gives the common-reflection description immediately. If there is one y, align the three sites as a frozen triangle. They lie on the genuine circle belonging to y, hence are noncollinear. Every other vertex is frozen to all three and is fixed by trilateration. Only y can move, which gives its own bisector as the common line. Thus the remaining finite search needs only multiplicities 1 and 2.

## Ten vertices

The direct finite checker starts with the normalized marked pair 0,(1,0,0,0) of multiplicities 1 or 2. It extends with increasing residue codes, retaining only candidates at norms zero or one from every chosen position. It separately tries multiplicities 1 and 2 at every new position. A prefix failing any of the three hereditary tests can safely be discarded; no completion can repair it. The final diagnostic tests whether the graph's nonisolated vertices are a single complete bipartite graph with one side of size one, or with both sides of size two.

| Last diagonal coefficient | Ten-site candidates reaching the final checks | Passing all hereditary tests | Passing configurations with a different marked graph |
|---|---:|---:|---:|
| −1 | 1,798 | 0 | 0 |
| +1 | 5,960 | 792 | 0 |

No condition on the independence number is used. An independent search enumerated maximal allowed F₃ supports, deleted hitting vertices from each forbidden marked K₄, identified support graphs up to isomorphism, then tested weights 0,1,2 on 17 and 15 containing graph types for the plus and minus forms respectively. That calculation also excludes every non-reflection outcome above nine. The direct search is smaller and avoids graph-isomorphism code.

For n>10, every ten-site restriction satisfies the same actual-realization hypotheses whenever it contains a mark. Restrictions with no marks already have the required empty pattern. A graph consisting of a single allowed component and isolates is characterized by absence of induced triangles, P₄, 2K₂ and K₂,₃. Indeed two nontrivial components would contain 2K₂. A connected triangle-free graph without an induced P₄ is complete bipartite: it has diameter at most two, and the neighbours of a fixed vertex form an independent side. Two adjacent vertices outside that side and outside the root would either make an induced P₄ back to the root, or make a triangle with a common neighbour. Every vertex outside the side must be adjacent to every vertex in it, since a missing edge would then have distance at least three. Finally the K₂,₃ exclusion leaves only stars or K₂,₂. All four forbidden graphs have at most five vertices, so an occurrence would persist in a ten-site restriction.

A star lets one align the entire frozen complement of its centre, leaving one possible moved site. In the two-by-two case n≥10 gives at least two globally isolated sites to use as fixed anchors. The circle and height argument in `essential-terminal-multiplicity.md` then bounds each marked multiplicity by two. In particular all the geometric consequences previously proved assuming n≥79 apply for n≥10. The explicit nine-site Euclidean configuration in `essential-terminal-nine-site-sharpness.md` shows that the threshold is optimal.

The finite proof above is computational in the displayed two cases. The archived exact integer/modular replay is independent of Lean. A stock kernel formulation of this finite step and of the field-to-realization bridge has separate verification status.
