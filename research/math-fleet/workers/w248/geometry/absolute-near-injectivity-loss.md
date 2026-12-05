# Absolute control of all original sphere sizes near first congruence collisions

Write R=⌊log_α n⌋, where α=((3+√13)/2)^(1/4). In both the original signed and the projective finite modular groups with their canonical generators, let hₙ(r) be the sphere size and h∞(r) the corresponding integral size. For every fixed nonnegative b and all n large enough,

    0 ≤ h∞(r) − hₙ(r) ≤ O_b((1+log n)^{C_b}),   for all r≤R+b.

More uniformly there are constants C,c>0 such that for integers b≥0 with b≤cR the loss of the **entire ball** at radius R+b is at most

    exp(C(b+1) [1+log(1+R/(b+1))]).

In particular the absolute loss is n^{o(1)} whenever b=o(log n), uniformly across the moduli. This bounds the number of actual individual congruence identifications before counting signed or projective spheres. At the baseline R itself the exact Pell exception and losses four/eight appear in geometry/sharp-injectivity-dichotomy.md.

## Bounding non-extremal letters

Let w be an actual circular spelling formed by concatenating a word for one vertex in the integral ball with the inverse of a word for a different vertex in the same reduction fiber. Its length m≤2R+2b. For all large n in the stated range, m<n, so no nontrivial principal parabolic can occur. The principal-trace congruence excludes elliptics and gives ρ(w)≥n²−3. In the signed case two distinct integral vertices projecting to the same signed finite vertex are distinct projectively, since n>2; an integral scalar relation is impossible. Thus central sign choices can be restored after passing to the projective alphabet s,t,t⁻¹. The circular norm bound gives

    0 ≤ D=m log α − log ρ(w) ≤ 2b log α + log(n²/(n²−3)).

Group all consecutive t,t⁻¹ in w into maximal nonempty translation runs and assign one following s to each. Let ℓ be the number of translation letters in a run and k its absolute net translation. There is a positive absolute η with

    (ℓ+1)log α − log λ(k) ≥ η(ℓ+1)

for every run except one consisting of three equal letters. Indeed the per-letter norm rate log λ(ℓ)/(ℓ+1) has the unique maximizer ℓ=3, goes to zero at infinity, and k≤ℓ. In the case ℓ=3 and k<3 there is again a strict gap. Every extra s beyond a single separator costs log α. Thus the total lengths, including their paid separators, of all bad runs, plus the number of extra rotation letters, are O(D). This follows by rotating w at a run boundary and using submultiplicativity on the product, which bounds its spectral radius independently of the chosen cut.

Among neighboring good runs separated by exactly one s, consider the pairs with equal signs. Take a maximal disjoint matching among these offending adjacencies on the cycle of runs. Its size is at least one third of their number, since an edge meets at most its two neighbors. Each selected pair loses an additional fixed positive amount log(α⁸/√83) in the norm bound: the corresponding two-block product has Frobenius norm √83. Rotate the product at the boundary of one of these groups and use submultiplicativity, grouping each selected pair. Hence there are O(D) offending interfaces as well.

Mark all letters of bad runs and their paid separators, all extra separators, and the good triple plus separator on one side of each offending interface. One may mark the separators around the resulting components as well, multiplying the constant by at most an absolute factor. The number of marked positions is O(D). Every complementary interval is a substring of the eight-periodic word

    t t t s t⁻¹ t⁻¹ t⁻¹ s t t t s …

with one of eight possible starting phases. The same assertion holds at the cyclic seam. For purposes of counting linear spellings, cut the circle at the given origin.

## Counting fibers, including multiplicity

Put Q=C₀(b+1) with an absolute C₀ large enough. For a fixed m, allow up to Q marked positions. The number of possible linear words is bounded by

    Σ_{i=0}^{min(Q,m)} binom(m,i) 3ⁱ 8^{i+1}.

Here each removed letter has three options and each unmarked interval has at most eight possible phases. If Q≤m/2 the usual binomial bound gives exp(O(Q[1+log(1+m/Q)])). For larger Q the trivial bound 3ᵐ is enough. The number of possible lengths m≤2R+2b and cuts into the two endpoint words contributes only an additional polynomial in R, absorbed by the displayed estimate since Q≥1.

Every pair of integral endpoints with the same finite image produces at least one such projected spelling and cut. Conversely the two substrings determine the projective integral endpoints. In the signed case fixing a projected spelling and cut gives at most four ordered endpoint pairs upstairs, since each projected endpoint has two signs. Multiple spells for one pair only increase this upper bound. This argument retains the potentially cancelled letters at the join; the quantitative run defects already charged them.

For a finite fiber of size t over the original integral ball, the excess t−1 is bounded above by the number of unordered pairs in the fiber. Sum the preceding bound over the witnessed pairs. This yields the ball estimate. Every element in a finite sphere at radius r is the image of an integral element of exact radius r, by lifting a shortest spelling letter for letter. Hence sphere loss is nonnegative and bounded by the loss in any larger ball. Finally if b=o(log n), then (b+1)log(1+R/(b+1))=o(log n).

The argument also allows exact computation of all discrepancies in a fixed offset window in time polynomial in log n for fixed b in the ordinary bit model. Enumerate the marked patterns, perform exact integer matrix multiplication, test a nontrivial principal congruence and all cuts with endpoint lengths ≤r, and deduplicate integral endpoints per reduced matrix. Every enumerated actual spelling and eligible cut witnesses membership in the radius-r ball even when it was not geodesic. For signed groups, a substring with a rotation realizes both signs and a pure translation has its unique actual spelling sign. This counts precisely every nontrivial fiber. Matrix coefficients have O(log n) bits in this window. No traversal of Θ(n³) original vertices is needed for this localized calculation.
