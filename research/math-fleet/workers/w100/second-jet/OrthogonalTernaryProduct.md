# The second differentiated equation at the orthogonal ternary product

Let C be a C² field of real symmetric cubic tensors on a connected open subset of ℝ³. For a first derivative tensor J write J_v for its derivative cubic in direction v. The midpoint quartic of JD Jones is bilinear in C and J,

    Q_C(J)(v) = 2 C(v,J_v(v,v)) + 5 J_{C(v,v)}(v,v) − 4 J_v(v,C(v,v)).

If Q_C(DC)=0 everywhere and at some point the field is a nonzero multiple of the product of three mutually orthogonal real linear forms, then C is constant throughout the connected domain. Subsequent values need not factor into linear forms. The proof uses only the quartic and its first spatial derivatives. In particular, this handles a ternary value where the ordinary first-jet operator has a two-dimensional kernel.

## An open second-derivative criterion

Given a fixed cubic C₀, let V be the space of first derivatives and W the space of vector-valued quartics. Put K=ker Q_{C₀} and k=dim K. Suppose for every nonzero J∈K the vectors Q_{J_w}(J), as w ranges over spatial directions, span a space of dimension at least k modulo im Q_{C₀}. Then there is a neighborhood of C₀ in the space of cubic values on which the derivative of every C² solution vanishes wherever it takes values in the neighborhood.

Otherwise take values C_i→C₀ realized by solutions with nonzero derivatives J_i, normalized to norm one. Differentiating the equation in each direction w gives Q_{(J_i)_w}(J_i)∈im Q_{C_i}; scaling the whole first derivative preserves this inclusion by quadratic homogeneity. Pass to subsequences for which the unit J_i converge to J and the image spaces have a common dimension and converge in the Grassmannian. Their limit L contains im Q_{C₀}, since Q_{C_i}v→Q_{C₀}v for every v. Rank-nullity and the existence of a nonzero J_i give dim(L/im Q_{C₀})≤k−1. All limiting Q_{J_w}(J) lie in L, contradicting the hypothesis. This proves the criterion. Where a solution is near C₀ its derivative vanishes; the level set of C₀ is consequently open as well as relatively closed. Connectedness makes the solution constant when the level set is nonempty.

## The two kernel vectors and the sign evaluations

Use orthonormal coordinates numbered 0, 1, 2. Normalize the symmetric product by C_{ijk}=1 for three distinct indices and zero otherwise. This is a nonzero scalar multiple of the tensor representing xyz. A first jet has 30 coordinates J_{l,abc}, with a≤b≤c. The attached exact integer verifier gives the following basis for the two-dimensional kernel; omitted entries vanish.

| l,abc | K | T |
|---|---:|---:|
| 0,000 | −1 | 1 |
| 0,011 | −1 | −3 |
| 0,022 | −3 | 7 |
| 1,001 | 1 | −7 |
| 1,111 | 1 | −3 |
| 1,122 | 3 | −5 |
| 2,002 | −2 | 8 |
| 2,112 | 2 | 0 |
| 2,222 | 0 | 2 |

The rank bound 28 follows by elimination over 𝔽₁₀₀₉ at integer evaluations. Each displayed vector vanishes exactly on the full {−2,−1,0,1,2}³ grid, so every coordinate quartic vanishes identically by interpolation. The vectors are independent. Together these establish the rank over ℝ.

At a sign vector h put p=h₀h₁h₂. Then C(h,h)=2p h and C(h,·)=p(hhᵀ−I). Consequently Q_C(A)(h) is parallel to h for every A. Thus the differences h_i Q(h)_i−h₀ Q(h)₀ (i=1,2), at the four sign vectors with h₀=1, annihilate the image of Q_C. For J=aK+bT apply these eight linear functionals to Q_{J_w}(J) for w=e₀,e₁,e₂. This gives an 8×3 matrix whose entries are quadratics in a,b.

Five of its 2×2 minors, expanded in the ordered basis (a⁴,a³b,a²b²,ab³,b⁴), have coefficient determinant −204051433560311070720. The included verifier reconstructs the matrix from the three contractions, then computes the minors and this integer determinant. Hence the minors cannot all vanish at any (a,b)≠(0,0). Their matrix has rank at least two. The open criterion with k=2 proves the result. Orthogonal coordinate changes preserve the contractions; nonzero scaling leaves the kernel and the image space unchanged.

This is a mathematical proof with an exact arithmetic certificate. The full neighborhood and connectedness argument has no Lean receipt.
