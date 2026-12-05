# The first boundary value in the complete-lower-layer problem

This is a mathematical derivation for the registered H2 hypotheses, independent of a pending Lean formalization. Let p be the target ridge size and k=m−p≥2. Fix an inclusion-maximal integral-acyclic extension, suppose its lower (p−1)-layer is complete, and let M be a nonempty stopping subfamily of missing p-ridges. Suppose |M|=3k. The canonical local incidence count supplies a (p+1)-face T with odd M-incidence. The refined tally forces precisely three marked facets. Write A={a,b,c} for their omitted vertices in T, F=T∖A, and W=V∖T, of size h=k−1.

For w∈W, encode the p-faces having w as their only exterior vertex as a graph E_w on T. An edge xy records (T∖{x,y})∪{w}∈M. Every marked vertex of A has positive degree. Every incident vertex outside A has degree at least two: the stopping condition applied at that unmarked facet gives a second incident edge. Thus |E_w|≥2. When |E_w|=2, both edges are among the three pairs of A, by the canonical parents-selected lemma. None of these three pairs can occur in every E_w. Its complementary (p−1)-face has both in-T enlargements in M, so an edge common to every E_w would give a full star of missing ridges, ruled out by the integral filling.

Let P contain unordered pairs of distinct exterior vertices that occur together in some face of M with exactly those two exterior vertices. If E_v≠E_w then {v,w}∈P. More precisely, for each edge xy of their symmetric difference there must be a face (T∖D)∪{v,w}∈M with {x,y}⊆D and |D|=3. To see this, apply stopping at w to (T∖{x,y})∪{v}. The neighbor contains w. It must retain v, since the same edge is absent at w. The rest is a subset of T∖{x,y}. Use v and w in the opposite order for the other direction.

The physical decomposition into exterior cohorts gives

`3 + sum_w |E_w| + |P| ≤ |M| = 3h+3.`

Equality in this tally rules out all members with at least three exterior vertices and gives precisely one actual two-exterior face for every pair in P.

## All exterior labels are equal

Their common size is at least three, since two edges among the three pairs of A would give full stars. Thus they all have size three, P is empty and the tally is exact. The common graph has no internal pair of A. Three edges cover all three vertices of A, hence each edge joins its own marked vertex to an unmarked endpoint. Positive unmarked degrees are at least two, so all the unmarked endpoints are one and the same vertex x. The common graph is the three-edge star centered at x.

Consequently M consists exactly of F'∪{i,j,u} where F'=T∖(A∪{x}), {i,j} is a two-element subset of A, and u∈{x}∪W. The symmetric difference of the full p-stars at F'∪{a,b} and F'∪{a,c} is nonempty and contained in M. At any (p+1)-face the number of its facets in a full p-star is zero or two. Their symmetric difference likewise has even incidence everywhere. This contradicts the odd-coface property of every nonempty subfamily of missing ridges. If T has no vertex outside A, the common graph was already impossible.

## Distinct exterior labels, with a label of size at least three

Let P₀ be the set of unlike pairs. The canonical two-label count gives |P₀|≥h−1. Since every label costs at least two and at least one label costs three, the tally is exact. There is a unique label of size three at one vertex w. Three distinct labels would give |P₀|≥h and overspend, so all remaining vertices have one common size-two label. It comprises two pairs among A. Neither pair can belong to E_w, as that would give a full star. Choose any other vertex v. There is exactly one (v,w)-face. Its omitted triple D must contain both small-label edges, hence D=A. All three exceptional edges also have to lie in D, as none is shared. But only one of the three pairs of A remains available. This is impossible.

## Distinct exterior labels, all of size two

All labels are two-edge subsets of the three pairs in A. Any two such labels intersect, while no pair is common to all labels. Thus at least three labels occur, so |P₀|≥h and the tally is exact with P=P₀. For an unlike pair, its two differing edges together cover A, so the unique physical face over that pair omits exactly A inside T. Every member of M contains the same (p−2)-face F. The graph-cut obstruction excludes such a nonempty stopping subfamily over a complete lower layer.

## The registered H2 boundary case

**Theorem in ordinary mathematics.** Let n≥2 and k=m−n≥2. Suppose the original complex has dimension n, is integrally acyclic, and contains every (n−1)-face. If it is missing at most 3k of the n-faces, it has an acyclic extension on the same vertices, of the same dimension, that contains every n-face. In particular this settles the first cardinality value of the registered hard H2 statement, which begins at exactly 3k missing n-faces.

Choose an inclusion-maximal dimension-n integral-acyclic extension Y. If Y is incomplete, its whole family M of missing n-faces is nonempty and stopping, and its lower layer remains complete. The upstream odd-coface cost gives |M|≥3k, while passing to an extension gives |M|≤3k. The preceding exhaustive classification excludes equality, so Y contains every n-face. The cases h=1 and p=2 need no omitted hypotheses. A varying-label case already requires h≥2, and a homogeneous three-edge graph with no unmarked vertex is impossible.

The counting and original-chain arguments above have received an independent mathematical review. Formalization is in progress. The strict checker has not certified the complete equality classification or this unconditional boundary theorem. The remaining H2 cases have at least 3k+1 missing n-faces.

## The registered parent at the same boundary

For every positive dimension n, the original vertex, dimension, complex and integral acyclicity assumptions suffice for the registered conclusion whenever the number of initially missing n-ridges is at most 3k. No lower-layer condition is needed for this result. For n≥3 and k≥4, the already verified quadratic H1 bound applies because 3k < (k+1)². First take an acyclic extension with complete (n−1)-layer, then apply the H2 result above. Each enlargement can only decrease the missing n-ridge count. The existing canonical small-dimension and small-codimension theorems cover the remaining parameters.

The complete [H2 equality source](ThreeDensityEquality.lean) and [registered root wrapper](ThreeDensityRoot.lean) are committed. The [base equality kernel](https://github.com/tharunekam/math-work/actions/runs/47517954663) accepted all thirteen modules on source `9ea0a2724bfd54ad1abf0bc925522c8be2e87e70`, including binary coboundary exclusion, physical saturation and exchange, and the constant, mixed and small arithmetic cases. All twelve audited declarations use only the standard axioms. Its [full raw receipt](../warm-cover-receipts/47517954663-1/r3-9ea0a2724bfd54ad1abf0bc925522c8be2e87e70/checker.zip) has SHA-256 `e1f6b2431d312da3816858c39496b66bc1d1df2338116a0e40f0e52b6bb48814`. The [integrated pinned checker](https://github.com/tharunekam/math-work/actions/runs/47521890888) accepted `W112.ThreeDensityRoot.registered_at_three_density` at W112 `3380c87203eb7a2a1a2887320bddd5f383fe4c99`. All 26 modules and 40 commands passed. An independent audit matched all 25 requested declarations and found only the standard axioms. The [complete round-four receipt](../warm-cover-receipts/47521890888-1/r4-3380c87203eb7a2a1a2887320bddd5f383fe4c99/checker.zip) has SHA-256 `e8006e08bf534524e3298e4d6759e4822af0b3c5ba4203dbaa01e388bb946863`. This boundary gives a sufficient condition on the input and leaves the unrestricted original problem open.

[Canonical local-incidence extension](StoppingIncidence.lean) · [Graph-cut obstruction](GraphCore.lean) · [Three-density proofs](ThreeDensityAndGraphCores.md)
