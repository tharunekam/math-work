# Erdős 241: barriers for profile and cyclic reductions

Date: 2026-12-04. Worker: w34. Root status: IN_PROGRESS.

These are mathematical research notes, not an accepted proof of Erdos241.erdos_241. The exact root skeleton still has one explicit sorry and is excluded from helper checks. The results below identify valid finite identities and gaps that must not be hidden by a limiting or modular reduction.

## 1. The convolution cap already implies the marginal constraints

Let μ be a probability measure supported on [0,1], let μ̃ be its reflection, and suppose μ*μ*μ̃ has a Lebesgue density h. Put q dx = μ*μ*μ̃*μ̃. Suppose λ h ≤ 2 almost everywhere, for λ>0.

For almost every real t, define measures on [0,1] by

P_t(da) = (λ/2) h(a−t) μ(da),
Q_t(da) = (λ/2) h(a+t) μ(da).

The a.e. qualification is essential if μ is singular: Tonelli/Fubini shows that translations of a Lebesgue-null exceptional set are μ-null for almost every t. Thus P_t,Q_t ≤ μ. Reflection symmetry of q gives their common mass s=λq(t)/2. Exchangeability of the two positive and two negative coordinates in the fourfold convolution gives

∫a d(P_t−Q_t)(a) = λ t q(t)/4.

One can prove this as an equality of densities of finite signed convolution measures, so no pointwise conditional-density assumption is required. If V_μ(s) denotes the greatest possible difference of first moments of two submeasures of μ with mass s, then

λ |t| q(t)/4 ≤ V_μ(λq(t)/2).

Since V_μ(s) ≤ 1−s for a probability measure on [0,1], this implies

(2+|t|) λq(t) ≤ 4.

Consequently, adding the exact quantile or interval marginal inequalities to a limiting program that already assumes λh≤2 adds no constraints. A new argument must retain some discrete information that this program omits.

### An explicit feasible witness above the desired coefficient

Take μ to be uniform probability on [0,1]. Its signed triple density is

h(x) = (x+1)^2/2                  for −1≤x≤0,
       3/4−(x−1/2)^2             for 0≤x≤1,
       (2−x)^2/2                 for 1≤x≤2,
       0                          otherwise.

The formulas agree at the endpoints and max h=3/4. Thus λ=8/3 satisfies λh≤2. All the preceding marginal constraints also hold. This is an exact obstruction to proving λ≤1 using only this relaxation. It is not a construction of integer B3 sets and is not a counterexample to Erdős 241.

## 2. A finite certificate for a nearly saturated shift

Let A⊂ℤ be a finite B3 set, m=|A|, D=A−A, and t∉D. Write R=R4(t) for the number of ordered quadruples a+b−c−d=t, and Δ=2m−R. Consider unordered pairs on the positive and negative sides. Let

- k count representations with both pairs having distinct entries;
- i count those with only the positive pair repeated;
- j count those with only the negative pair repeated;
- z count those with both pairs repeated.

Then R=4k+2i+2j+z. Signed-triple uniqueness says that each element of A occurs on the positive side of at most one such representation, and likewise on the negative side. In ℤ, z≤1: two doubly repeated representations give the same nonzero difference after division by 2, and B2 uniqueness identifies their entries.

Set h=(Δ+z)/2 and K=k+i+j+z. The missing positive and negative supports have cardinalities h−z−j and h−z−i. Hence i,j≤h−z. Summing the K representation equations and cancelling the common sum of A gives

K t ∈ hA−hA.

Both remaining sides have exactly h summands: repeated positive entries plus missing negative entries, and repeated negative entries plus missing positive entries. Also

K=(m−h+i+j+2z)/2,
(m−h)/2 ≤ K ≤ (m+h)/2.

If Δ≤2r, parity together with z≤1 gives h≤r. This is an actual finite compatibility constraint across the labels of a shift. It does not by itself control enough shifts at a deficit proportional to m to close the asymptotic gap.

At the exact integer maximum R=2m−2, we have h=1,z=0. Thus:

- if m is even, (m/2)t ∈ D;
- if m is odd, either ((m−1)/2)t ∈ D or ((m+1)/2)t ∈ D.

For m≥2 and nonzero relevant multipliers, this bounds the number of exactly maximal shifts by m(m−1) in the even case and 2m(m−1) in the odd case. Such O(m²) counts are smaller than a window of order m³, but do not yield a fixed leading improvement for shifts whose deficit grows with m.

## 3. Integer sharp bounds require a torsion check in cyclic groups

The checked integer inequality R4(t)≤2m−2 must not be used without qualification after reduction modulo M.

An exact counterexample is A={0,1,5,19} in ℤ/30ℤ. Its 20 triple-multiset sums are distinct modulo 30, so it is B3. For t=15, t∉A−A but R4(t)=8=2m, exceeding 2m−2=6. The associated exact-integer replay is included with these notes.

An odd saturation example is A={0,10,100,301,813} in ℤ/1505ℤ, t=602. Its 35 triple-multiset sums are distinct; t has order 5 and R4(t)=9=2m−1. The unordered representations have weights 4,4,1:
(0+10)−(100+813), (100+813)−(10+301), (301+301)−(0+0).

The rectangle decomposition does give a useful scope test. Full saturation R4=2m forces all components to be C4, m even, and (m/2)t=0. Saturation R4=2m−1 forces m odd and m t=0. Thus multiplication by 2m being injective rules out both exceptional values, and the correction applies in prime cyclic groups with p>2m. This observation is a paper argument, not yet part of the Lean helper receipt.

For general groups one must not silently assume z≤1 in Section 2. For example A={0,1} in ℤ/4ℤ is B3 and t=2 has two doubly repeated representations. The saturated cases above use Δ≤1, which separately limits such components.

## 4. Information lost by weak profile limits

For a B3 set in a group where the stated repeated-sum condition holds, let r_D(t)=#{(a,b)∈A²:a−b=t}. Then r_D(0)=m and r_D(t)=1 on D\{0}. Exact counting gives

R4(0)=2m²−m,
R4(d)=4m−4   for d∈D\{0},
Σ_t r_D(t)R4(t)=6m³−9m²+4m.

There are m(m−1) nonzero difference points, but their weighted mass is not negligible:

m^(−3) Σ_{d∈D\{0}}R4(d)=4(1−1/m)².

Although the rescaled difference points have vanishing Lebesgue density when m³ is comparable to N, the product above retains nonzero mass. Weak convergence alone does not preserve products with this concentrated discrete structure. An argument that replaces both factors by smooth limiting densities requires additional justification.

## 5. Primary-source scope checks

Nathan Tung, “Linear equations and chromatic thresholds in B_h sets,” arXiv:2606.30767v2, 2 July 2026, Proposition 1.4:
https://arxiv.org/abs/2606.30767
https://arxiv.org/pdf/2606.30767

For B_h subsets S of a cyclic group of order M, the proposition bounds nonzero Fourier coefficients by |Ŝ(ξ)|^h ≤ ceil(h/2)! floor(h/2)! M−|S|^h+O_h(|S|^(h−1)). For h=3 the leading term is 2M−m³. The proof counts disjoint mixed signed sums and bounds the Fourier transform of their complement. Theorem 1.3 additionally assumes avoidance of a specified equation on more than 2h variables and coprimality of its coefficients to M. That avoidance is not automatic for an arbitrary B3 set. These results do not assert the coefficient-one integer asymptotic.

The local-grid paper https://arxiv.org/pdf/1903.07931 concerns full grid neighborhoods. Our difference graph has a rook-grid neighborhood with its diagonal removed, so its classification theorems cannot be applied without a separate argument.

The lattice/B_h equivalence in https://arxiv.org/pdf/1409.5276 and the fixed-cardinality, growing-h results in https://arxiv.org/pdf/1610.01341 do not settle the regime here: h=3 is fixed and |A| grows.

## Next unresolved step

Find a rigorous constraint on many shifts that retains the discrete labels, exceptional difference points, or joint Fourier structure and is strong enough to force m³≤(1+o(1))N. No such argument is currently proved in this packet.
