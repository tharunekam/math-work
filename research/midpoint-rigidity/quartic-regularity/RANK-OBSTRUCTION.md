# First-order rank tangency and mixed second derivatives at a ternary harmonic cubic

Let C be the symmetric ternary cubic with C000 = −1, C011 = 1 and all other sorted entries zero. Its polynomial is −x³ + 3xy². For the necessary quartic system P from the accompanying strategy notes, two rank strata have a common nonzero tangent jet at C. The differentiated quartic equation and symmetry of second derivatives nevertheless force every twice continuously differentiable solution to have zero derivative at that value. These are pointwise statements. The second result does not by itself give constancy of an arbitrary field attaining that value.

## Joint first-order obstruction

Order the thirty derivative components by the spatial slot followed by lexicographic unordered tensor triples, with zero-based coordinates. P_C has rank 28, as certified by a 28 × 28 determinant of 115113338999930880000 and the following independent null vectors j and n:

| jet | nonzero index-to-value pairs |
| --- | --- |
| j | 4 ↦ −3, 12 ↦ −3, 17 ↦ 3, 21 ↦ −1, 26 ↦ 1 |
| n | 29 ↦ 1 |

A direction D annihilates all (r+1)-minors to first order at a matrix M of rank r exactly when D(ker M) is contained in im M. This follows by reducing M by invertible row and column operations to its rank normal form: the zero southeast block entries of D become derivatives of these minors, and every other minor derivative vanishes. With M = P_C, the three matrices D = P_{j_i}, i = 0,1,2, satisfy this criterion on both null-basis vectors. The packet provides six sparse integer vectors u[i,k] with P_C u[i,k] = P_{j_i}k, for k in (j,n).

For the flattening, ker C is the z-axis and im C is spanned by C_0 and C_1. Contracting j_i with z gives, in order, −3 C_1, 3 C_0, and 0, all in the image. Conversely n_2 contracted with z has nonzero zz entry, which is zero throughout that image. Thus j spans the simultaneous tangent jets. The pure null jet n also fails symbol tangency: the zzzz monomial in the z output of P_{n_2}n equals 3, and the corresponding row of P_C is identically zero. This is an explicit obstruction to the strategy of using only the two rank bounds and their first derivatives.

## All second jets at the specified value

Write an arbitrary solution jet V at this value as λj+μn. If H_{ia} denotes the second derivative in spatial slots i,a, then H_{ia}=H_{ai} and

    P_C(H_i) + P_{V_i}(V) = 0.

In spatial direction i=2, the zzzz monomial in the z output reads 3μ²=0: the bilinear table in the ordered basis j,n is [[0,0],[0,3]] and the row of P_C is zero. Thus μ=0 even without any local rank assumption.

When V=λj, the second derivatives are H_i = −λ² u[i,j] + p_i j + q_i n. In tensor slot 001, both kernel corrections vanish in the first two spatial directions. The indicated entries of u[0,j] and u[1,j] therefore give

    (H_01 − H_10)_001 = −33 λ².

Equality of mixed partials forces λ=0. This proves the unrestricted pointwise zero-derivative conclusion.

The independent homogeneous-coordinate grid calculation in verify_ternary_jet.py also reports ranks 59 and 62 for the second-derivative linear system before and after adding all three quadratic columns. It represents the quartic polynomial by its values along selected directions. The monomial certificate here represents that same polynomial directly by its coefficients and needs only two scalar obstructions.

## Alternative intrinsic argument on the orbit

Suppose the entire field takes values in scalar multiples of the orthogonal orbit of the cubic above, with the scalar everywhere nonzero. The unit generator m of its one-dimensional radical exists smoothly locally. The tangent calculation forces V=λj in each orthonormal frame with the cubic equal to ρC. Differentiating the radical identity gives

    ρ C(∂_v m, ⋅, ⋅) = −V_v(m, ⋅, ⋅).

The three displayed flattening contractions and unit length give ∂_v m=(3λ/ρ)m × v in an oriented frame with m=e₂. In particular the derivative of m is skew-adjoint. The Euclidean Killing equation then forces all second partials of m to vanish: twice commuting mixed derivatives and using skew symmetry in the derivative and vector slots gives each second derivative equal to its negative. Hence m is affine on each small ball. Since its squared norm is constant, its affine linear part is zero. The displayed equation gives λ=0, so the entire cubic field is constant on a connected domain satisfying this orbit hypothesis.

## Reproduction and scope

Run `python verify_rank_obstruction.py` in this directory. The standard-library checker uses verify_radial.matrix and the integer Bareiss determinant in quartic_symbol. It reads rank-obstruction.json, independently assembles all matrix rows from the coefficients, and checks all preimage, null-vector, flattening and mixed-partial identities by exact integer arithmetic. The grid calculation was performed independently before exchanging the final quadratic obstruction.

The analytic source deriving the quartic equation and proving the all-dimensional midpoint theorem with additional jet and geometric information is JD Jones's MIT-licensed MidpointRigidity work, as attributed in the main notes. The example and the two verifications here address an exploratory shorter proof strategy. No nonconstant solution of the quartic system is exhibited, and no general theorem for arbitrary ternary or higher-dimensional cubics follows just from the tests at this value.
