# Uniform bound for any prescribed affine ratio

**Proposition.** Let S consist of n distinct points in the real plane, with at most four on each line. For any real λ different from 0 and 1, let Tλ count ordered pairs (a,b) in S² for which (1−λ)a+λb belongs to S. There is an absolute constant C such that

    Tλ ≤ C n² / (log(2+n))^(1/132).

The estimate is uniform in the coordinates of S and in λ. Consequently, four-point lines containing three distinct points with ratio in any set Λ of m allowed values number at most C m n²/(log(2+n))^(1/132). This proves the desired little-o estimate for this subfamily when m=o((log n)^(1/132)). No availability of such a restricted ratio list is assumed for general point sets.

## Energy comparison

Assume n≥1. For a finite set A write r_A(v) for the number of ordered pairs in A² with difference v and E(A)=Σ_v r_A(v)². Put U=(1−λ)S and V=λS. If r(z) counts representations z=u+v with u in U, v in V, Cauchy–Schwarz gives

    Tλ² ≤ n Σ_z r(z)² = n Σ_h r_U(h) r_V(h) ≤ n sqrt(E(U) E(V)) = n E(S).

For the middle equality, u+v=u'+v' is equivalent to u−u'=v'−v. Each nonzero scalar multiplication is injective and preserves the energy. This comparison also holds for (F(a)+G(b)) in an arbitrary n-element output set when F and G are injective affine transformations of the plane. Every four-rich line counted for Λ yields an ordered pair of distinct points on that line for at least one λ in Λ. Each such ordered pair identifies a unique line. Summing Tλ over Λ is therefore an upper bound.

## A set with small doubling cannot fill a long progression

If S contains a subset B of size b in a proper generalized arithmetic progression P of rank r and volume |P|≤F b, fix a side of length L. Holding the other coordinates constant partitions P into |P|/L fibers. Every nontrivial fiber is contained in a straight line and covers at most four points of B. For sides of length one the inequality below is automatic. Hence b≤4|P|/L, so L≤4F. Multiplying over all sides gives b≤|P|≤(4F)^r. The argument is uniform in the real step vectors and does not need them to be linearly independent over the reals. Properness ensures that the parameter box maps injectively to P.

## Quantitative conclusion

Set K=n³/E(S)≥1. Apply Theorem 1.2 of Reiher and Schoen with their ε=1/4. It gives B⊆S with b≥(3/4)nK^(-1/2) and |B−B|≤C₁K⁴ b. If D=|B−B|/b, Plünnecke's inequality with base B and increment −B gives |B+B|≤D² b. In detail, there exists nonempty X⊆B for which |X−B−B|≤D²|X|; a translate of −B−B lies inside it. Thus the doubling constant L₀=|B+B|/b is O(K⁸).

By Green and Ruzsa, Theorem 1.1, B is contained in a proper coset progression of rank at most C₂ L₀⁴ log(2+L₀) and size at most exp(C₂ L₀⁴ log²(2+L₀)) b. Its finite subgroup is trivial in the additive real plane. Write F for the stated size factor. The fiber bound gives

    log(2+n) ≤ C₃ K⁶⁴ log³(2+K) ≤ C₄ K⁶⁶.

Indeed log b≤r log(4F), with r=O(K³² log(2+K)) and log(4F)=O(K³² log²(2+K)). The lower bound on b pays a further O(log(2+K)). The last inequality follows since log³(2+K)/K² is bounded for K≥1. Therefore E(S) ≤ C₅ n³/(log(2+n))^(1/66). The energy comparison proves the proposition.

## Scope

This is a research deduction from published additive-combinatorics theorems. A counterexample of positive four-line density would have to evade every list with o((log n)^(1/132)) ratios, even when the list depends on the configuration. Ratios can vary from line to line, and summing the uniform bound over an unrestricted set does not give the registered R22.H2 theorem. No priority claim is made for this consequence.

## Sources

- Christian Reiher and Tomasz Schoen, *Note on the Theorem of Balog, Szemerédi, and Gowers*, Theorem 1.2. https://doi.org/10.1007/s00493-024-00092-5
- Ben Green and Imre Z. Ruzsa, *Freiman's theorem in an arbitrary abelian group*, Theorem 1.1 and the definition of a proper coset progression. https://arxiv.org/abs/math/0505198
- Yufei Zhao, *Graph Theory and Additive Combinatorics*, section 7.3, Plünnecke's inequality. https://ocw.mit.edu/courses/18-225-graph-theory-and-additive-combinatorics-fall-2023/
