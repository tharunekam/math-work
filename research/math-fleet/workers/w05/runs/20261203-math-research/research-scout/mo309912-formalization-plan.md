# Formalization plan for the 32-vertex nonneighborly witness

The [canonical comparison](mo309912-canonical-comparison.md) records the later source check and the accepted neighborly proof. This earlier planning note concerns an unimplemented refinement.

The stronger goal classifies every pair of distinct labels in both projections. Write a label as `(j,s)` with unsigned direction `j∈Fin 16` and one of two signs `s`. In either projection the pair `(j,s),(k,t)` is exposed exactly when `j≠k`. The sixteen omitted unordered pairs are therefore indexed explicitly by `j`. Prove this classification and singleton exposure before deriving the registered existence theorem. The official statement in the cached brief requires equal positive distances and the displayed projection properties. An additional affine-independence proof is unnecessary for that theorem.

## 1. Finite arithmetic and labels

Define the 16 unsigned directions as the eight standard unit vectors and the eight columns of the rational orthogonal matrix in the written proof. Encode a signed label by offsets for positive and negative copies, together with an explicit bijection to `Fin 32`. Keep the sign-flip involution and extraction of the unsigned direction independent of the coordinate representation.

Multiplying all simplex coordinates in the rational construction by 20 gives integer data. Let `a_j` be the corresponding direction multiplied by 10. Its coordinates are integers. Write `w_j` for the row of the order-16 Sylvester matrix with the constant column deleted. For an E label put the ambient vertex at `(2s a_j,0,5w_j)`. For an H label use `(0,2s a_j,5w_j)`. Independently of the projection formalism, prove these small Gram identities over the integers, then cast them to the reals once.

- Within either basis, the Gram matrix of the eight `a_j` is `100I`. Across the bases, every absolute inner product is at most 40.
- The Gram matrix of the `w_j` has diagonal 15 and all off-diagonal entries −1.
- The 32 ambient vertices have squared norm 775 and all distinct pairs have inner product −25. Opposite signs on the same direction give `−400+375=−25`. Distinct directions have zero contribution from their occupied first two blocks and the third contributes −25. Each pair has squared distance 1600, hence distance 40 by nonnegativity.

Use reduction on the two small integer tables or the tensor-factor identities. Ordinary kernel evaluation on closed integer arithmetic can establish these identities. The existing independent Fraction check is supporting evidence, outside the Lean proof. Signed cases then follow algebraically.

### Optional integer certificates for this witness

Index the two signed integer frames by `pᵢ,qᵢ∈ℤ⁸`, with `qᵢ=pᵢ` on E and `qᵢ=−pᵢ` on H. A single formula gives the ambient integer array `vᵢ=(pᵢ+qᵢ,pᵢ−qᵢ,5wⱼ)`. The diagonal and antidiagonal projection formulas in section 2 then produce `D₊(pᵢ)` and `D₋(qᵢ)` after casting to the reals. One kernel-checked finite calculation could replace the abstract support estimates as follows.

| Integer certificate | Closed index range | Claim |
| --- | ---: | --- |
| Ambient Gram matrix | 32² = 1,024 pairs | The dot product of two rows of `v` is 775 for equal labels and −25 otherwise. |
| Vertex support | 32² = 1,024 pairs per frame | For the frame Gram matrix `G`, the diagonal entry is 100 and every off-diagonal entry is at most 40. |
| Edge support | 32³ = 32,768 triples per frame | For different unsigned directions `i,j` and `k` outside both endpoints, `Gᵢₖ+Gⱼₖ+20 ≤ Gᵢᵢ+Gⱼᵢ`. Equal endpoint scores follow from Gram symmetry and the constant diagonal. |

Here the Gram entries are eight-term integer dot products for the two frames and 31-term integer dot products for the ambient data. The second frame can reuse the first frame's certificates through the permutation that changes the sign on H and preserves unsigned directions. A generic lemma commuting integer-to-real casts with finite dot products transports all the closed equalities and inequalities. The argument for absence of an antipodal edge stays symbolic. Under the strict-outsider convention, a second pair of opposite labels outside the proposed edge cannot both have functional value strictly below zero.

These are proposed inputs to ordinary kernel `decide`. They have not been compiled. The size of a kernel reduction depends on the encoding of sums and arrays as well as the number of triples. If the triple check is expensive, evaluate rows separately or prove the support bounds from the two small basis Gram tables above. The generic real projection and exposure arguments are needed under both approaches.

## 2. The two subspaces and projections

Let `J(f,g,u)` concatenate coordinate blocks of lengths 8, 8, 15 into `EuclideanSpace ℝ (Fin 31)`. Prove a single block inner-product identity for arbitrary vectors. Use nested `Fin.append` and split the finite inner sum twice. This representation avoids transporting submodules through a coordinate-space isometry. Over the reals the star in the dot-product formula simplifies to the identity. [Euclidean inner products and squared distances](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/InnerProductSpace/PiL2.html) · [Fin.sum_univ_add](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Fin.html#Fin.sum_univ_add) · [Fin.append_left and Fin.append_right](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fin/Tuple/Basic.html#Fin.append_left)

Let `Dε(x)=J(x,εx,0)` for `ε=1,−1` and let `Kε` be its range as a real linear map. First-block restriction is a left inverse, hence the induced linear map from the eight-dimensional Euclidean space into its range is injective. The finrank inequality gives `8≤finrank Kε`. For the required orthogonality, two arbitrary elements of the two ranges have pairing `⟨x,y⟩−⟨x,y⟩=0`. [LinearMap.finrank_le_finrank_of_injective](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Dimension/StrongRankCondition.html#LinearMap.finrank_le_finrank_of_injective) · [finrank_euclideanSpace_fin](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/InnerProductSpace/PiL2.html#finrank_euclideanSpace_fin) · [Submodule.isOrtho_iff_inner_eq](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/InnerProductSpace/Orthogonal.html#Submodule.isOrtho_iff_inner_eq)

Prove `Kε.starProjection (J(f,g,u)) = Dε((f+εg)/2)`. The candidate lies in the range by construction. For each `Dε(y)` the residual's inner product is zero by the block identity and `ε²=1`. The official lemma `Submodule.eq_starProjection_of_mem_of_inner_eq_zero` takes `v∈K` and `∀ w∈K, inner ℝ (u−v) w=0` and concludes `K.starProjection u=v` in this order. The variant `Submodule.eq_starProjection_of_mem_orthogonal` takes `u−v∈Kᗮ`. [Projection characterization](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/InnerProductSpace/Projection/Basic.html#Submodule.eq_starProjection_of_mem_of_inner_eq_zero)

For every simplex label the projected vector is now `Dε(x)` where `x=s a_j` on E and `x=εs a_j` on H. The first blocks thus take the same set of 32 values for each sign, with the same opposite-label involution. Every candidate exposing normal lifts to `Dε(z)`. Its value on the projected vector is exactly `2⟨z,x⟩`.

## 3. Exposure and the stronger conclusion

For a single vertex `x` choose `z=x`. The unscaled support value on the selected vertex is 100, and every other label has value at most 40. For distinct unsigned directions `x,y`, choose `z=x+y`. Within one basis the endpoints score 100, every outsider scores at most 80. Across bases the endpoints score at least 60, ordinary outsiders score at most 40, and the two negative endpoints score below zero. Thus the selected labels are exactly the maximizers. These inequalities also witness that each normal is nonzero and defines a proper supporting face.

For an opposite pair, any linear functional taking a common maximal value at both endpoints must take value zero there. Since every point has a negative partner, maximality at zero forces that functional to vanish on the entire projected configuration. This rules out an exposed pair whenever exposure requires a proper supporting face or requires every outsider to lie strictly below. If the definition uses relative boundary, the midpoint is zero and the signed standard basis spans an eight-dimensional cross-polytope containing a relative neighborhood of zero. Prove this last fact only if the canonical definition actually needs topology.

Package the pair classification separately for each projection, with the same unsigned index comparison on the right. Then derive the registered graph equivalence and existence using the explicit dimensions and distances. The stronger result remains available even though the registered main omits the missing-edge count.

## Source-dependent checks

Read the exact canonical `ExposedIn` declaration before implementation. Determine the index-set type, whether the exposing object is a vector or a bundled functional, whether it lives in the projected subspace, and which condition excludes a supporting hyperplane containing the entire image. If its relative-boundary or properness conventions differ, retain the faithful mathematical edge classification and document the semantics before claiming a formal result. The cited Mathlib declarations were checked in the public documentation. Their availability at the repository's exact pinned commit still requires verification. The three numbered sections are internal interfaces for a single eventual submission file. No target Lean body or checker result exists for this witness.
