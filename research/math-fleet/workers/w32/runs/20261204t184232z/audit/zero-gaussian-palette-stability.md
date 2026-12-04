# Stability and extremizers for zero Gaussian norm palettes modulo split integers

Worker w32 / Erdos661.erdos_661. Finite ordinary proof, not an additional Lean checker receipt. This identifies the obstruction to balancing the construction in audit/near-balanced-gaussian-norm-divisibility.md by simply saturating the same zero-divisibility masks. It is not a lower bound for arbitrary actual real distance sets.

## 1. Statement

Let M be a positive integer all of whose prime divisors are 1 mod 4, O=Z[i], and A,B nonempty subsets of O/MO. Suppose N(a−b)≡0 mod M for every a∈A,b∈B. Define the mask efficiency δ=|A||B|/M² and for split-only Q define
    U(Q)=∏_{p^f∥Q}[1+f(1−1/p)],  U(1)=1.
There exist Q|M and a Gaussian ideal J⊃MO with norm M/Q such that the entire union A∪B lies in one coset of J modulo MO, and
    δ ≤ U(Q)/Q ≤ 1/√Q.                                                 (1)
Thus Q≤δ⁻². If the efficiency stays bounded below by a fixed positive constant, only a bounded residual integer Q remains after removing a common Gaussian ideal, uniformly in M. More precisely U(Q)=Q^o(1) as Q→∞ by the elementary divisor estimate U(Q)≤τ(Q).

If δ>9/25 then Q=1 and both masks are contained in one coset of a norm-M ideal. The threshold 9/25 for this containment cannot be lowered uniformly: at M=5 take, in split coordinates, one set to be the origin and the other the union of the two axes. The product of the cardinalities is 9, and the union is not contained in one coordinate line. The exact extremizers for δ=1 are A=B the same full norm-M ideal coset. There is no disjointness assumption on finite masks (disjoint spatial point sets can use the same residue).

As J=(γ) is principal and |γ|²=M/Q, any integral lifts in this union are in one set z₀+γO. Translating and dividing by γ is a Euclidean similarity, and the original divisibility M|N(a−b) then says precisely Q|N((a−b)/γ). It does not say that the remaining point masks fill the rescaled plane; additional restrictions and preasymptotic sparsity are still possible.

## 2. Removing common coordinate powers

Fix p^e∥M and identify O/p^eO with R_e×R_e, R_e=Z/p^e, so that N becomes multiplication. The two coordinate ideal directions correspond to the two conjugate factors of p. Let A_p,B_p be the projections of the global masks, and C=A_p∪B_p. The local cross products vanish: any one coordinate projection of a member of A and of a member of B can be chosen independently of the other because the original condition applies to *every* pair. This does not assume CRT independence within either mask.

Take the maximal j₀,k₀ in [0,e] for which the first (respectively second) coordinate is constant on C modulo p^j₀ (respectively p^k₀). If j₀+k₀≥e choose smaller nonnegative j≤j₀,k≤k₀ with j+k=e. Then C is contained in a coset of the coordinate rectangle with index p^e; in particular |A_p|,|B_p|≤p^e. Use local residual exponent f=0.

If j₀+k₀<e let j=j₀,k=k₀,l=j+k,f=e−l>0. Subtract one fixed point (c_x,c_y) of C, then map the containing rectangle to R_f² by
    (x,y) ↦ ((x−c_x)/p^j mod p^f, (y−c_y)/p^k mod p^f).
This is well-defined; each fiber in the rectangle has p^k possibilities in the original first coordinate and p^j in the second, hence p^l points. Let A′,B′ be the images. All their cross products vanish mod p^f. Their union has neither coordinate constant mod p, by the maximality of j₀,k₀. We now classify precisely what can remain.

## 3. The local pair when neither coordinate is constant modulo p on the union

Let f≥1 and q=p^f. Suppose X,Y⊂R_f² are nonempty, all (x₁−y₁)(x₂−y₂)=0 in R_f, and their union is in no common residue-coordinate line modulo p. Write X₀,Y₀ for their images in F_p². Over the residue field each point of one color must align in a row or column with every point of the other.

Case 1: X₀={s}. Since the union has no common coordinate, Y₀ has a point on each of the two coordinate axes through s, strictly off s. Take a lift b with b₁−s₁ a unit and a lift c with c₂−s₂ a unit. Against any x∈X the product condition with b forces x₂=b₂ *exactly in R_f*, and the one with c forces x₁=c₁ exactly. Thus X itself is a singleton. Its opposite set is contained in a translate of {(u,v):uv=0 in R_f}. The latter has q[1+f(1−1/p)] elements: sum the (p−1)p^(f−h−1) first coordinates of valuation h<f times p^h second coordinates, and add q at first coordinate zero. Hence |X||Y|≤qU(q). The same argument holds if Y₀ is a singleton.

Case 2: both residue images have at least two points. If X₀ contains no pair differing in both coordinates, it is contained in one row or column: two distinct points on a row already force every other point of X₀ onto the same row, and the column case is identical. Those two points likewise force all Y₀ onto that line. This contradicts the assumption. Therefore X₀ has diagonal corners (a,b),(c,d), a≠c and b≠d. Then Y₀ is contained in {(a,d),(c,b)}, hence equals this pair. The reverse reasoning shows X₀ consists exactly of its original two corners. For x in any one X₀ corner, the two opposite-color corners provide one unit first-coordinate difference and one unit second-coordinate difference. Their lifts force first and second coordinates of x exactly, as in Case 1. There is just one lift in X over each corner, and likewise for Y. Thus |X|=|Y|=2 and |X||Y|=4≤qU(q) for p≥5.

This also describes the residual local shapes, beyond a bound: one mask is a singleton with the other in a translated zero-product set, or both masks form opposite pairs of corners with uniquely forced coordinates. There are no further cases at a residual local prime.

## 4. CRT and the sharp bound

At the above p^e, use the common coordinate rectangle defined by j,k. Its index is p^(j+k)=p^(e−f). From §§2–3,
    |A_p||B_p|/p^(2e) ≤ U(p^f)/p^f
with value 1 at f=0. For f>0, this uses |A_p|≤p^(e−f)|A′| and the same for B. For f=0 both local cardinalities are bounded by the rectangle size p^e. Across primes the rectangles together are a coset of a Gaussian ideal J containing MO, of norm ∏p^(e−f)=M/Q, Q=∏p^f. Indeed, in each split algebra these coordinate power conditions define an ideal rectangle after translation; CRT gives an ideal of O/MO, then pull it back to O. The index is the stated norm.

Even for correlated masks, |A|≤∏|A_p| and |B|≤∏|B_p|. Multiplying gives δ≤U(Q)/Q. Since 1+f(1−1/p)≤1+f≤5^(f/2)≤p^(f/2), this is ≤Q^(−1/2). For any f≥1 the individual factor [1+f(1−1/p)]/p^f decreases with f, and at f=1 its value (2p−1)/p² decreases with p≥5. Hence Q>1 implies δ≤(2·5−1)/5²=9/25. Finally, for Q=1 the common ideal coset in O/MO has exactly M²/M=M elements. Equality |A||B|=M² forces A and B each to fill it. Conversely any full coset of a norm-M ideal J has every cross difference in J=(γ), hence norm divisible by M, and has precisely M elements mod MO (a norm-M ideal contains MO because M=γγ̄).

For comparison with the positive near-balanced example, taking one mask to be the zero residue and the other the entire zero-norm surface yields Q=M, δ=U(M)/M, so the first inequality in (1) is attained. Deleting the origin from the rich surface to make the spatial colors automatically disjoint changes its size from F(M) to F(M)−1. CRT splitting singleton/rich roles between the colors can rebalance a residual component's point counts, but does not improve its product bound.

The general checked modular palette inequality proves δ≤1 under the same zero condition. This finite ordinary argument adds the equality and stability description; its proof does not invoke Fourier analysis or analytic number theory.
