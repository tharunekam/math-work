# Tightness after tuple deletion is exactly a matroid base condition

Let M be a fixed integer matrix of rank t with e=ht columns, h≥2. Discard redundant output rows first, keeping t independent integer ones. Take arbitrary nonempty finite role subsets A_j of an ordinary B_h row. Overlap and equality of colors are allowed. Write r_M(y) for the number of tuples in their product with Mx=y, and P=∏_j|A_j|. The following are equivalent:

1. For every ε>0 there is a K independent of the row and its subsets, such that at most εP tuples have r_M(Mx)>K.
2. Uniformly over these products, Σ_y r_M(y)² ≤ (h!)^t P.
3. The columns of M can be partitioned into h rational bases, each of size t.
4. Every column subset J satisfies |J|≤h rank_Q(M_J).

In (1) one may limit the tests to disjoint equally sized or comparable-sized color pools of finite rows with N sites and diameter O_h(N^h). In the other direction, if (4) fails, write k=|J|−h rank M_J>0 for any violated subset. In every such critical-diameter row with pools of cardinality at least cN, the fraction of all tuples with multiplicity ≤K is at most O_{M,c,h}(K/N^k). Thus almost all tuples have growing representation multiplicity. This addresses boundedness after deleting a small fraction of inputs. The [triangular criterion](CriticalGapMatrixClassification.md) instead characterizes an upper bound on every fiber.

## Fourier proof and converse counting

For one pool write S_j(θ)=Σ_{a∈A_j}exp(2πiaθ). Its full 2h-th moment is at most h!|A_j|^h: the h-sum of each ordered h-tuple determines its unordered multiset, admitting at most h! orderings. If m_j is the j-th integer column, orthogonality on the t-torus gives

    Σ_y r_M(y)² = ∫ ∏_j |S_j(m_j·θ)|² dθ.

Group the columns according to (3), and apply Hölder with h factors of exponent h. For each basis B, the torus homomorphism θ↦(m_j·θ)_{j∈B} is surjective and preserves Haar probability. Its matrix has nonzero integer determinant, not necessarily ±1. The h-th power of the corresponding factor therefore integrates to ∏_{j∈B} ∫|S_j|^{2h}. This gives (2). Markov's inequality under uniform tuple sampling gives (1), with K=(h!)^t/ε.

The equivalence of (3) and (4) is the matroid partition theorem applied to the rational column matroid. The independent classes must all be bases because there are exactly ht columns. A direct reference is J. Edmonds, *Minimum partition of a matroid into independent subsets*, Journal of Research of the National Bureau of Standards, Section B, 69B (1965), 67–72. [Official DOI](https://doi.org/10.6028/jres.069B.004).

Now suppose |J|>h rank M_J. Fix all coordinates outside J arbitrarily. The remaining image lies in a translate of a subspace of dimension r=rank M_J, and projection on r coordinate entries can be made injective on that subspace. On pools of a common diameter O(N^h), those r entries each have range O_M(N^h) after subtracting the common lower-endpoint contribution. Thus at most O_M(N^{hr}) outputs are possible, irrespective of the fixed other coordinates. At most K times this many inside tuples can have global multiplicity ≤K; global multiplicity dominates multiplicity with the outside coordinates frozen. Divide by ∏_{j∈J}|A_j|≥(cN)^{|J|} and average the outside coordinates. The bound also permits site-distinct tuples and disjoint pools: choose disjoint pools of sizes ≍N in the finite power-sum blocks of diameter O_h(N^h), which exist with arbitrarily large N.

## Weighted form and smooth critical test measure

Replacing A_j indicators by arbitrary complex coefficients f_j on B_h gives

    Σ_y |Σ_{Mx=y} ∏_j f_j(x_j)|² ≤ (h!)^t ∏_j ‖f_j‖₂².

Indeed the same h-sum decomposition bounds each scalar 2h-th moment by h!‖f_j‖₂^{2h}, by Cauchy in each fiber. No sign or rank-incidence assumptions are added. In particular the original nontriangular 2×6 example with columns (1,0),(1,0),(1,1),(1,1),(0,1),(0,1) admits three disjoint rational bases. It has arbitrarily large fibers in dense finite B₃ rows by the explicit [synchronized construction](CriticalGapMatrixClassification.md); nevertheless K=36/ε controls multiplicity for all but ε of its tuples on every row. The failure of a uniform maximum does not itself force a positive-density effect.

As in [the sharp uncolored test](SharpUncoloredLinearPacking.md), take the smooth positive half-line measure μ of density (h!)^{1/h}x^{1/h−1}/Γ(1/h). Its h-fold convolution has density bounded by h!. For a compactly supported site weight f∈L²(μ), disintegration or Cauchy–Schwarz against the product μ^h gives
‖(fμ)^{*h}‖²₂≤h! ‖f‖₂^{2h}, where the right norm is in μ and the left is Lebesgue. This statement also follows first for simple weights by taking conditional expectations on each sum, using its density bound, then passing by approximation. Apply Plancherel on ℝ^t and Hölder with the same h bases. Ordinary change of variables contributes ∏_B |det M_B|^{−1/h}. Since each basis spans a sublattice of Γ=Mℤ^e, each determinant is at least covol(Γ). The pushforward of ⊗_j f_j μ under M therefore has an L² density g satisfying

    ‖g‖²₂ ≤ (h!)^t /covol(Γ) · ∏_j ‖f_j‖²_{L²(μ)}.

This is the full weighted second-moment packing inequality at the output lattice's physical normalization. It holds simultaneously for all matrices in the base-partition class, including nontriangular ones with large actual integer fibers. Moreover the homogeneous μ is invariant under the normalized dilation μ(E)↦λ^{−1/h}μ(λE); independent restrictions and such physical rescalings of every input are allowed. These inequalities alone do not rule out a positive homogeneous cubic growth law.

The [exact validator](verify_matroid_tuple_multiplicity.py) checks the overloaded-column criterion against direct base partitioning on 420 matrices and compares 246 weighted Fourier energy bounds against direct integer counts. For the displayed nontriangular example a seven-site B₃ input has total squared multiplicity 1,367,137, below its bound 4,235,364. [Native receipt](receipts/matroid-tuple-multiplicity.json).
