# Exact initial spheres above the worst-case logarithmic radius at almost every level

Let Gₙ be the original signed modular group at level n, and use its stated signed word metric. Outside O(N^0.995) exceptional integers n≤N, the reduction from the integral group is injective on its whole ball of radius ⌊3.36 log n⌋. The same holds simultaneously for the projective quotient. Consequently every original sphere through this radius has exactly its infinite integral cardinality, including the Fibonacci formulas after the first few layers. Logarithms are natural.

The worst-case sharp coefficient at the beginning of collisions is 1/log α=3.3479437… from the explicit principal-relation family in geometry/sharp-injectivity-dichotomy.md. The density assertion improves that coefficient for exact equality of the balls. A complementary consequence of geometry/absolute-near-injectivity-loss.md is that for every fixed b only polylogarithmically many n≤N have a collision before ⌊log_α n⌋+b. For b=o(log n) that number is N^{o(1)}. Indeed all the potentially colliding integral words in a dyadic interval share an O(b+1) absolute extremal norm-defect budget. One word fixes its trace, and |tr K−2ε|=h n² with 1≤h≤O(α^{2b}) leaves at most O(α^{2b}) candidate moduli. Summing dyadic intervals gives the assertion.

## Pair estimates for all cyclically shortest kernel words

A shortest nontrivial principal projective element at any such level has a cyclically reduced spelling. Rotation of the spelling conjugates the element and preserves membership in the normal kernel. Immediate inverse cancellations, including at the cyclic seam, would shorten it. For large n a relation of length O(log n) cannot be elliptic or parabolic, by the elementary principal trace and parabolic translation estimates in the exact-systole note. Thus the spelling is cyclically a string of blocks T^{εᵢkᵢ}S with kᵢ≥1, εᵢ∈{−1,1} and total length ℓ=Σ(kᵢ+1). Let Aᵢ be the integral block matrix. Products of adjacent pairs give both inequalities

    ρ(W) ≤ ∏_{i odd} ||Aᵢ Aᵢ₊₁||,    ρ(W) ≤ ∏_{i even} ||Aᵢ Aᵢ₊₁||.

For an even number of blocks these follow from submultiplicativity and cyclic conjugacy. For an odd number apply the even case to the doubled word W² and use ρ(W²)=ρ(W)². The resulting uniform bound is ρ(W)≤∏ᵢ ||Aᵢ Aᵢ₊₁||^{1/2} with cyclic indices.

The squared Frobenius norm of a pair with run magnitudes k,l and sign product e is Fₑ=(ekl−1)²+k²+l²+1. Since the determinant is one, its operator norm squared is x=(Fₑ+√(Fₑ²−4))/2. Define P₀(F)=2, P₁(F)=F and Pⱼ₊₁=FPⱼ−Pⱼ₋₁. Then x²⁰≤P₂₀(F)=x²⁰+x⁻²⁰. Use the nonnegative symmetric matrix indexed by positive run magnitudes

    Mₖₗ = [P₂₀(F₊)+P₂₀(F₋)] / m^{k+l+2},     m=159200.

If the number of cyclic blocks is d, at most twice tr(Mᵈ) bounds the sum of m^(−2ℓ) ρ(W)^80 over all linear block descriptions. Indeed the squared-norm exponent per interface is 20, the length weights multiply to m^(−2ℓ), and specifying the sequence of sign products determines all signs after choosing the first one. Allowing all sign-product sequences, including incompatible ones, gives an upper bound.

## Exact rational certificate for the infinite matrix

Put uₖ=(k+1)⁴⁰/m^{k+1}. Since P₂₀(F)≤F²⁰ and Fₑ≤(k+1)²(l+1)², one has Mₖₗ≤2uₖuₗ. On 1≤k≤12 choose the positive rational vector recorded in geometry/density-moment-certificate.json, with a common denominator 10⁵⁰. Beyond 12 take wₖ=100000uₖ. The exact script bounds Σ_{l>12} uₗ² geometrically from the decreasing ratio u_{l+1}/uₗ. It then checks all twelve finite coordinates and the entire tail to give

    (Mw)ₖ ≤ (999/1000)wₖ   for every k≥1.

The largest certified upper ratio on the first twelve coordinates is below 0.988645 and the tail bound is below 0.068893. All these comparisons in the reproducer are rational. Decimal iteration merely guesses the twelve integer numerators subsequently certified exactly. Mₖₗ≤D wₖwₗ for some finite D, because the ratios uₖ/wₖ are bounded. Positivity therefore bounds tr(Mᵈ) by D(999/1000)^{d−1}Σwₖ². This proves that the summed moment over all finite circular words is finite without any interchange of a divergent trace series.

## Counting exceptional moduli

Consider N≤n≤2N. A collision by radius ⌊c log n⌋, c=3.36, supplies a nontrivial projective principal word of length ℓ≤2c log(2N), with ρ(W)≥N²−3. A signed collision also gives a projective collision because the two signs above a single integral projective element remain distinct modulo n>2. Rotate a shortest such relation to start with a translation block. In the summable moment series its weight is at least a constant times N^{160−4c log m}. Thus there are O(N^{4c log m−160}) possible integral words. The certificate checks log(m)<5989/500 by a positive rational Taylor partial sum, giving the rational exponent bound 3076/3125=0.98432.

For any one such word, n² divides one of tr(W)±2; the divisible integer is nonzero. The cyclic extremal bound ρ(W)≤α^ℓ gives |tr(W)±2|≤O(N^{2c log α}). The quotient by n² has size O(N^{2c log α−2}), and for each fixed sign and nonzero integer quotient there is at most one n. In particular 2c log α−2<0.00928, using α<1.3481 and log α<0.299. The sum of the two level-count exponents is <0.99360<0.995. A geometric sum over dyadic intervals proves the announced all-level bound. With the standard divisor estimate one can take any exponent larger than the word-count exponent 4c log m−160 instead.

Source geometry/density_moment.py was checked byte-for-byte at 910ae1baf465c0a7f8e1a0e3536e05c8eafc1fa6, SHA-256 e96db7f430e3a1be8cf12fb61ed4b6c53495a1f02b20213493785eb118c4383f. Full rational certificate cb6290a95af23b3a79befa06584e11fe46b1c814.
