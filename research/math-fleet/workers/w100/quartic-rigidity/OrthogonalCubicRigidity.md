# First-order rigidity of orthogonally decomposable midpoint tensors

Let V be a real Euclidean space of finite dimension d. Identify a symmetric cubic form C with its commutative multiplication C(v,w) by the inner product. A first jet J assigns to each direction a symmetric cubic. Jones's quartic midpoint equation, with the same signs and scaling as the registered jet calculation, is

    Q_C(J)(z) = 2 C(z,J(z)(z,z)) + 5 J(C(z,z))(z,z) − 4 J(z)(z,C(z,z)) = 0.

The results below need only this equation. They apply, in particular, to the smooth cubic-symmetric midpoint fields for which Jones derives it. The finite Lean file checks the ten linear algebra implications in the proof. The dimension-independent coordinate reconstruction and the differential argument are given here.

## The exact kernel at a diagonal value

Suppose an orthonormal basis diagonalizes the cubic, with C(eᵢ,eⱼ)=0 for i≠j and C(eᵢ,eᵢ)=cᵢeᵢ. Write N for the span of the basis vectors with cᵢ=0. Then

    ker Q_C = N* ⊗ Sym³(N*)

where these covectors vanish on the orthogonal complement of N. In particular the nullity is m·binom(m+2,3) for m=dim N.

Write the coefficients of J as J[a;o,b,c], symmetric in o,b,c. The o-component of the quartic is

    Σ_{a,b,c} J[a;o,b,c] (2 cₒ zₒ zₐ z_b z_c + 5 cₐ zₐ² z_b z_c − 4 c_c zₐ z_b z_c²).

For each equation (output o and degree-four monomial), the union of o and the monomial indices is exactly the same set as the indices of each contributing jet coefficient. Thus the matrix splits by exact supports, each of size k≤4. This keeps multiplicities when ordered b,c coincide or are interchanged.

For a nonzero cᵢ set tᵢ=cᵢ and otherwise set tᵢ=1. Substitute zᵢ=yᵢ/tᵢ. For the column [a;i,j,h], every entry in output o is multiplied by tₒ/(tₐ tᵢ tⱼ tₕ) compared with the same entry at binary weights cᵢ/tᵢ. This is invertible row and column scaling. Permute the indices on the support to put its s nonzero weights first. If s=0 the block vanishes. For s>0 the following integer minors (with one row per column) have the indicated determinants.

| Support size | Columns | Determinants in order s=1,…,k |
| --- | ---: | --- |
| 1 | 1 | 3 |
| 2 | 6 | −560, 560 |
| 3 | 9 | −3,225,600, −7,526,400, −18,439,680 |
| 4 | 4 | 1,920, −3,136, −3,136, 3,136 |

The JSON records the output and monomial of each selected row, the jet column indices, the matrix, the determinant and its integer adjugate. The verifier reconstructs the entries from the three tensor contractions and checks each integer matrix identity. Coordinates in the file are zero-based. This proves the asserted kernel in every dimension, including all signs and every rank.

## A field with pointwise orthogonal decompositions is constant

Let Ω be connected and open and let C be a C¹ field of symmetric cubics satisfying the quartic equation. Suppose every value admits an orthogonal decomposition. The bases, multiplicities, signs and ranks may vary with the point. Then C is constant.

Flatten C to the matrix F with entries F[o,(i,j)]=C[o,i,j], using unordered pairs of indices. Its rank at a diagonal point is the number r of nonzero diagonal weights. The open subset on which the rank is locally constant is dense: every nonempty open subset contains a point of maximum rank on that subset, and a corresponding nonzero minor remains nonzero nearby (rank zero on the entire subset is immediate).

Fix a point in this open set and keep its diagonalizing basis fixed when differentiating. The kernel formula already kills every coefficient of DC involving an active index. For each null output o and null pair i,j, choose the (r+1)-minor of F with its first r rows the active outputs, its first r columns their diagonal pairs, and remaining row o and column (i,j). It vanishes in the neighborhood of constant rank. At the center its only possibly nonzero cofactor is the bottom-right cofactor, the product of the r nonzero diagonal weights. Differentiation in any direction gives that product times DC[direction;o,i,j]=0. For r=0 this is just the derivative of a single entry of the zero matrix. Thus DC=0 at the fixed point. Continuity gives DC=0 throughout Ω, and local constancy plus connectedness gives the result. No choice of continuously varying orthonormal bases is needed.

## A single regular value also suffices

For each d, the matrix entries of Q_C depend linearly on C. Its injective locus is Zariski open and nonempty, since the diagonal cubic with all weights 1 belongs to it by the full-rank computation above. If a C¹ field satisfying the equation takes any one value C₀ in this locus on connected open Ω, then it is identically C₀. The fiber of C₀ is relatively closed by continuity. Near each point of that fiber the operator stays injective, forcing DC=0 on a small ball and C=C₀ there. Hence the fiber is relatively open as well. In particular any nonconstant example, if one existed, would have its entire image in the proper algebraic set where the quartic first-jet map is singular.

These conclusions remove the generic branch and all pointwise orthogonally decomposable fields from the local-fixed-direction problem. In the positive-amplitude case, d≥1 and any constant nonzero vector on a ball is a fixed direction for a constant field. The remaining higher-dimensional singular non-orthogonally-decomposable case requires additional work.

The quartic identity is from [JD Jones, Basic.lean](https://github.com/JD-Jones-ASES/EuclideanMidpointRigidity/blob/4929a3c843e8b8c2905581575d9d5644694e0c79/EuclideanMidpointRigidity/Basic.lean). The support decomposition, exact minors and rank-stratum proof above were developed for this W100 research branch.
