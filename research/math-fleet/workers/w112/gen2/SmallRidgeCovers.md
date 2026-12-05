# Covering the exceptional cofaces without a common outside vertex

Let X be an acyclic finite simplicial complex on m vertices of dimension n≥1, and put k=m−n≥2. A ridge has n vertices. Call an (n+1)-subset bad if it contains at least three missing ridges of X. Let R be a set of ridges such that no r in R lies in an old top simplex and every bad set contains at least one r in R. The ridges of R may belong to X.

**Theorem.** X has an acyclic extension of the registered dimension on the same vertices with all ridges present whenever |R|≤k, including an inclusion-minimal k-element cover of the vertices. The case R empty is the local two-missing-ridges theorem.

### Private top simplices

For each r and each vertex a outside r the (n+1)-set obtained by adjoining a is an available new top simplex. Another ridge s in R can lie in this coface only if s differs from r by replacing one vertex with a. Thus each other ridge prevents at most one choice of a. There are k choices and at most |R|−1 obstructions. Select a private coface t(r) for each r, containing no other marked ridge. These cofaces are distinct, are absent from X, and their signed boundaries on R give individual signed coordinate vectors.

### The needed integral homology

Let C be the complex of subsets of the vertex set containing no member of R. Its combinatorial Alexander dual is the union of the simplices on the sets V minus r, for r in R. Each nonempty intersection of these simplices is again a simplex. By the nerve theorem its homotopy type is the nerve N, in which a nonempty subfamily is a face precisely when it fails to cover V. Combinatorial Alexander duality over the integers identifies the reduced homology of C in degree n−1 with the reduced cohomology of N in degree k−2.

A simplicial complex on at most k−1 vertices has zero reduced cohomology in degree k−2. Indeed, with fewer vertices the dimension is smaller. On exactly k−1 vertices the only possible face of that degree is the full simplex, in which case the complex is contractible. This includes reduced degree zero when k=2.

On exactly k vertices reduced cohomology in degree k−2 can be nonzero only for the entire boundary of the (k−1)-simplex. If the full simplex is present it is contractible. Otherwise any proper subcomplex of its boundary is missing a facet. Its degree k−2 cohomology is zero over ℤ: the top simplicial coboundary onto its present facets is surjective. For k≥3 the coboundaries of codimension-one faces of the boundary sphere are signed differences of neighboring top-facet coordinates; orient the boundary coherently. Every present facet is adjacent to the missing facet and the restriction of their shared subface's coboundary is a signed unit on the present facet alone. For k=2 a proper nonempty subcomplex of the two-point boundary is a single point. The full-boundary nerve occurs exactly when R covers V and each proper subfamily fails to cover V. Away from this single case, every integral (n−1)-cycle supported in C therefore has an integral n-chain filling in C. We handle the minimal cover separately below.

### Recovering a physical basis in the vanishing cases

Use the W112 canonical projected boundary criterion. Let E be all missing ridges. Project the integral boundary lattice of the full simplex to its E-coordinates and call the image G. Two full ridge cycles with the same E-coordinates differ by a cycle in X. Acyclicity expresses their difference as an old top boundary, whose R-coordinates vanish because R is unused. Hence evaluation on R defines a homomorphism from G to the integral coordinate group on R. The private cofaces above split this map using actual signed top faces.

A vector in its kernel lifts to a ridge cycle vanishing on R. Its nonzero ridge faces therefore belong to C, so the integral vanishing just proved supplies a filling using only top simplices avoiding R. Conversely those columns belong to the kernel. Each such column on E has at most two nonzero entries, both signed units, since every bad top simplex meets R. The integral signed-column basis lemma selects a basis of their lattice from the actual columns. Adjoin the private cofaces to obtain an integral basis of G from actual new top faces. An old top face has zero projection and can be discarded from the kernel family. The verified selection equivalence now supplies the desired extension.

### Repairing the minimal k-element cover

Suppose R={r₁,…,rₖ} minimally covers V. For each i choose a private vertex xᵢ in rᵢ and in no other rⱼ. These k vertices are distinct. Put Y=V minus {x₁,…,xₖ}; it has exactly n vertices. Each rᵢ excludes the other k−1 private vertices and includes xᵢ. Its cardinality therefore gives a unique yᵢ in Y such that rᵢ is {xᵢ} united with Y minus {yᵢ}. The omissions yᵢ are not all equal, because the rᵢ cover all of Y.

Adjoin Y as one more marked ridge. It is unused: its only possible top cofaces are Y united with {xᵢ}, each of which contains the unused ridge rᵢ and therefore cannot be old. The dual nerve of the new avoidance complex is a cone with new vertex Y. Every proper set of the old indices, even together with Y, misses the unrepresented private vertex xⱼ. All old indices together cover V, both with and without Y. Hence the new nerve is exactly a cone on the boundary of the old (k−1)-simplex. Integral Alexander duality gives the required vanishing of the avoiding homology.

For each i choose j with yⱼ different from yᵢ. The physical top face rᵢ united with {xⱼ} misses yᵢ, so it does not contain Y. It cannot contain rⱼ, which includes yᵢ, or any third marked ridge, which would require a different private vertex. Its boundary on the enlarged marked family is therefore a signed i-th coordinate vector. These k private cofaces are absent from X and distinct. Now add the top face Y united with {x₁}. Its only marked ridges are Y and r₁, each with unit coefficient. Together the k+1 actual columns form a triangular integer matrix with diagonal entries ±1. This splits all marked coordinates even though no top coface through Y is private to Y. All other steps of the kernel argument remain valid. This proves the unrestricted |R|≤k bound.

The argument also gives a criterion for larger families. It is sufficient that some actual top cofaces restrict to a square matrix of unit determinant on the marked ridges and the integral cohomology of the noncovering-subfamilies nerve vanish in degree k−2. Nonvanishing says only that this proof need not find all kernel generators. It supplies no counterexample to same-vertex extension.

The integral projection and sparse-column steps develop W112's common-apex argument, which used a literal cone to fill the avoiding cycles. The nerve computation replaces that part. The chain-level equivalence is in `e72538c4044883cba68ee8d03626733bd4a8001a:research/math-fleet/workers/w112/SelectFacets.lean`. This note is an ordinary mathematical proof; the nerve step has not been checked in Lean.
