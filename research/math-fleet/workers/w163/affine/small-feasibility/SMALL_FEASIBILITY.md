# All sets of at most thirteen points admit a direction-affine primitive

Research only: exact target Erdos161.erdos_161.parts.i is still open. This extends the independent full-fiber descent at 0f3c4c3e4f93ef830d8450817f2190fd7c2ad0f2 and the basepoint-linear work at cbe46a610e7fcb01ab44e070299dc1669b721f4d. Credit W60 for the original endpoint equivalence, and W163's prior direction-affine, lift and fiber analysis.

Work in a finite binary vector space V. A compatible line sign on a set A is a normalized translation-invariant triangle sign c(x+y,x+z) whose sum on each tetrahedron of A vanishes. UF(A) means every such sign has a graph primitive on A of the form g(x,x+u)=h_u+l_u(x), where l_u is linear and l_u(u)=0. The values of h_u and l_u may depend on the direction u. This is universal feasibility, not an asymptotic Ramsey conclusion.

## 1. Local matching circuits and an extension criterion

For each nonzero u let E_u(A) be the matching of unordered u-edges in A. View these edges as distinct points in V/<u>, by sending {x,x+u} to x+<u>. A given symmetric graph g on A is direction-affine if and only if in each E_u(A) its labels sum to zero on every affine dependency (an even subset of the distinct quotient points with zero vector sum). Indeed a label function is the restriction of an affine functional precisely if it vanishes on the kernel of the augmented point map, by elementary linear extension; the functional on V/<u> pulls back to a linear term annihilating u plus its constant. It suffices to check inclusion-minimal nonempty dependencies, since a dependency containing a proper nonempty dependency splits as their disjoint union and the remainder is again a dependency.

A matching circuit uses an even number of edges, at least four because its quotient points are distinct. A four-edge circuit has quotient points forming a full affine plane (four distinct points with zero sum); its eight endpoints are exactly the inverse image of that plane, an affine 3-flat. Conversely the u-edges of a full affine 3-flat with u in its direction space form a four-edge circuit.

**Single-point extension criterion.** If UF(B) and p is not in B, and no minimal matching circuit of A=B union {p} involves an edge incident to p, then UF(A). For a compatible sign on A choose the ordinary anchor graph primitive. On B this graph differs from a direction-affine primitive by a vertex switch: their difference has every triangle sum zero, and anchoring expresses it as the sum of endpoint labels. Extend that switch arbitrarily to p. All old matching circuits have zero label sum, and there are no new ones by hypothesis. Hence the resulting graph is direction-affine on A by the first criterion. This proof preserves the old sign, rather than merely extending some graph.

A useful variant is: if all minimal matching circuits of A lie in one compatible full affine flat H, then UF(A). On H choose the direction-constant primitive supplied by the full-space splitting lemma of FIBER_DESCENT.md, adjust an arbitrary ordinary graph primitive on A by a vertex switch extending the one on H, and apply the circuit criterion.

## 2. Unique outlier for near-invariant sets

Suppose |A|=1 mod 4 and A minus {p} is invariant under translation by a nonzero u, while A minus {q} is invariant under nonzero v. Then p=q.

For u=v the translation matching on the ambient space has exactly one unmatched member in A, proving the assertion. For u != v they span a 2-space. In each coset of this 2-space count the number of u-pairs with exactly one endpoint in A (u-boundary), and analogously v-boundary. The global sum for each direction is exactly one. Consequently each coset has both boundary counts at most one. The sixteen possible occupancy patterns of a four-point square show that such a coset is empty, full, a singleton, or a triple. An empty/full coset has zero boundary counts; a singleton/triple has one of each. (The two-point patterns have a boundary count two in at least one direction.) There is therefore exactly one odd coset. Since |A|=1 mod 4, it has one point, not three. Its sole point is the unique unmatched member for both translations, so p=q.

This is a general structural lemma; it does not depend on a bound on ambient dimension. At |A|=3 mod 4, the analogous unique partial coset is a triple, where the two unmatched members can differ.

## 3. Universal feasibility through thirteen points

**Theorem.** For every finite binary vector space and every subset A of cardinality at most 13, UF(A).

If |A| <= 7, every matching has at most three edges and therefore no affine dependence. The local criterion proves the assertion for every ordinary graph primitive. Assume 8 <= |A| <= 13. Each matching has at most six edges, so a minimal circuit is of size four or six.

Case A: a six-edge circuit exists. Its twelve endpoints B form a set invariant under its edge direction u. The full-fiber descent theorem (FIBER_DESCENT.md, section 3) gives UF(B) since the quotient by <u> has six points and the base case applies. If A=B we are done. Otherwise |A|=13 and A=B union {p}. No four-edge circuit containing p is possible: its full affine 3-flat F would have seven other points in B. If u lies in the direction space of F, then p+u is one of those seven points, contradicting invariance of B and p not in B. Otherwise F and F+u are disjoint; B contains the seven points and their seven translates, contrary to |B|=12. No six-edge circuit containing p is possible either: it would have endpoint set A minus {q}, q != p, invariant under its edge direction v. The near-invariance lemma forces q=p since |A|=13=1 mod 4. Thus no minimal matching circuit involves p, and the single-point extension criterion proves UF(A).

Case B: no six-edge circuit exists. Every minimal matching circuit comes from an affine 3-flat contained in A. If none exists, every ordinary primitive works. If exactly one such flat H exists, the variant of the extension criterion for a single full flat proves UF(A).

If there are two distinct 3-flats F,G contained in A, their intersection has cardinality at least 16-13=3, hence exactly 4 (a 2-flat; the intersection of distinct affine 3-flats is empty or has size 1,2,4). Their union U has 12 points and is invariant under their common 2-dimensional direction subspace H. The quotient U/H has three points, so UF(U) by full-fiber descent and the base case. If A=U we are done. Otherwise A=U union {p}. Let V0 be the affine 4-flat spanned by F,G. Its four cosets of H consist of the three occupied ones in U and a single missing 2-flat M. If a third 3-flat K contained p and seven points of U, then K must be contained in V0: otherwise K intersect V0 has at most four points. This implies p in M. But an affine 3-flat K in a 4-flat intersects a 2-flat M that it meets in at least a 1-flat (dimension intersection at least 3+2-4=1), so K would have at least two points outside U, contrary to A minus U being {p}. Thus no 3-flat in A contains p. Under the case assumption there are no six-edge circuits, and the single-point extension criterion applies.

This completes both cases.

## 4. Consequences and next work

Any genuine universal direction-affine feasibility gap has at least fourteen vertices, independently of dimension; this is not inferred from the previous finite rank searches. The proof also shows why four-edge circuits are geometric (full 3-flats) and why near-invariant six-edge circuits can be removed rather than enumerated. The geometric obstruction at fourteen vertices changes: two 3-flats may now meet in a line, or multiple uncovered points may coexist, and six-edge circuit supports no longer have just one outlier. Next examine the intersection pattern of circuit supports of size 8 or 12 in a minimal counterexample of size >=14, and seek an inductive structural reduction or an explicit dual dependency outside the same-line triangle span. The minimum-size bound is for direction-affine feasibility only, not a bound on R_3 or a proof of the prize root.

The Lean companion formalizes the four-point orbit accounting and global boundary/occupancy arithmetic used in section 2. The remaining finite-dimensional geometric arguments and the full thirteen-point theorem are mathematical proofs in this note, not yet kernel-formalized. The independent finite audit exercises the near-invariance statement and the local geometric classification. No official checker or submission is appropriate for this research-only result.
