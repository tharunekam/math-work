# Smooth two-parameter families of minimum-rank Paley diagonals

For each prime p in {139,607,787,811,1571,1723,1999}, the explicit number-field orbit gives **272 distinct labelled ordinary rank-twelve diagonals over Fₚ**. Each lies on a smooth two-dimensional branch. Over ℤ/pᵐ, exactly p^(2m−2) diagonal lifts in its residue class have a unit twelve-by-twelve minor and all thirteen-by-thirteen minors zero. Exactly one lift in each residue class has any nontrivial weight-preserving graph automorphism.

## The normal equations

Order the first twelve vertices as the pivot. For a centered residue diagonal d₀ write the symmetric matrix in blocks A(d)=[[P,Q],[Qᵀ,U]]. Here P is 12×12 and U is 5×5. When det P is a unit, block elimination gives rank twelve precisely when the fifteen entries of the symmetric Schur complement S=U−QᵀP⁻¹Q vanish. Over finite local rings this is equivalent to vanishing of all 13-minors in this pivot chart. The matrix

$$K=\begin{bmatrix}-P^{-1}Q\\I_5\end{bmatrix}$$

then spans the kernel with normalized last five rows. At a rank-twelve point, the derivative of S in a diagonal direction y is Kᵀdiag(y)K. In row (a,b), a≤b, and column i, the Jacobian coefficient is KᵢₐKᵢᵦ. This formula follows directly by differentiating P⁻¹, or by multiplying the block elimination formula over dual numbers.

At the p=139 point with (t,w,z)=(20,6,0), det P=68 and the 15×15 Jacobian on coordinates 0,…,14 has determinant 60 in F₁₃₉. The [Lean source](RamseyPaleySmooth.lean) specifies the normalized K, checks A(d₀)K=0 and provides an explicit right inverse to the 15×17 normal map. It also identifies this map with diagonal compression and exhibits a diagonal realizing any prescribed vector of fifteen normal values. Separate native verification is tracked by the PR workflow.

The [exact finite computation](verify-smooth-orbit.js) treats all sixteen centered conjugates at each of the seven primes. It verifies A(d₀)K=0, the unit pivot and Jacobian, and full rank nine on the reflection-invariant diagonal directions. It counts all automorphisms preserving both adjacency and the residue weights by extending a partial permutation and testing all edges to previously assigned vertices. Each count is two, realized by the identity and reflection. Eight of the sixteen points at 139 have a collision between two orbit weights; the direct graph calculation includes those instances. Translating the 16 diagonals by all 17 possible centers gives 272 pairwise distinct tuples at every specified prime. Each translated Jacobian has a unit minor obtained by translating its column set. [All pivots and Jacobians](smooth-orbit.json).

## Exact lifting counts

For m≥1 fix the two unpivoted diagonal coordinates arbitrarily in their residue classes modulo pᵐ. The other fifteen coordinates are unique. Inductively, after a solution modulo pʲ has been chosen, lift its free coordinates arbitrarily by one digit. The required corrections to the other fifteen digits solve one linear system with the same invertible Jacobian over Fₚ. The Schur complement has integral coefficients on this open pivot chart, so this correction is exact modulo pʲ⁺¹. This proves the asserted count and gives, on passage to the inverse limit, a bijection of each ℤₚ-solution disk with (pℤₚ)². The same proof over any complete discrete valuation ring above ℤₚ with finite residue field F_q gives q^(2m−2) lifts modulo the mth power of its maximal ideal.

The characteristic-zero orbit gives a reflection-symmetric solution above each centered residue point: the successive defining roots are simple and lift at the specified prime. Each translated point has the translated reflection. If two symmetric solutions differ for the first time at the jth digit, that difference gives a nonzero reflection-invariant normal-kernel vector over the residue field. The measured rank nine on the nine invariant diagonal coordinates rules this out. A nontrivial graph permutation preserving a lifted tuple would also preserve its residue tuple, whose only nonidentity automorphism is the given reflection. Thus, in the 272 disks together, exactly 272 solutions modulo pᵐ have a nontrivial automorphism and exactly

$$272\bigl(p^{2m-2}-1\bigr)$$

have trivial automorphism. In the p-adic limit the disks contain uncountably many asymmetric solutions. The spectral lower bound gives minimum twelve over ℚₚ and any finite extension with odd residue degree. In even residue degree the same lifts have rank twelve and the separate spectral construction has rank nine.

Finally, the nonzero determinants at 139 imply that the characteristic-zero rank-twelve fitting locus is smooth of dimension two at this E-point. The projection to diagonal coordinates 15 and 16 is étale there. Every Galois conjugate and every translate has the same geometric property. Their determinant, separation and automorphism certificates continue to hold away from finitely many primes splitting E. Restricting to such primes inert in ℚ(√17) preserves the natural density 1/32 from the [dihedral field calculation](dihedral-field.md) and gives these same 272 disjoint families of rank-minimizing fits.
