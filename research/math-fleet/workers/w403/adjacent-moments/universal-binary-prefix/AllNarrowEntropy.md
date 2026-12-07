# Uniform entropy bound for every narrow exceptional support

Let T be any exceptional set of positive exponents with min T=R≥3 and T⊆[R,2R). There is **no restriction on the ordinary cardinality or height, the exceptional pattern, density, parity, or the valuation of the second forced word**. The number of such distinct T for which W₃(T)=W₁(S) is possible is at most

    2^52 (R+2) 2^(73R/100).

Thus at most a 2^(−0.27R+O(log R)) fraction of the R-bit masks can collide. This is a counting obstruction in particular for every narrow case in @kamijyojapan's W403 reduction, not an exclusion of every mask. It strengthens the earlier unconditional density estimate in [ConditionalUpperWords.md](ConditionalUpperWords.md); that earlier article has separate conditional results. Exponents here are ordinary actual weights 2^e, not unshifted Finset indices.

## Two forced words and the area test

Put M=2^R and encode T by its positive odd R-bit mask x, i.e. T contributes weights M·2^i for each marked bit of x. Write σ(x)=Σ x_i 2^(2i). The least exponent of S must also be R by the valuation of the nonconstant part of either moment. Let y and z be the first and second ordinary R-bit masks. Comparison modulo M³ gives

    y=3x mod M,   z=F(x)+g mod M,
    F(x)=−3x²−6σ(x)+σ(3x),    g=floor(3x/M).

Indeed the ordinary expansion is 1+My+M²(z+y²−σ(y)) modulo M³, the exceptional expansion is 1+3Mx+6M²(x²−σ(x)), and σ(y)≡σ(3x) mod M. All unmentioned ordinary marks are nonnegative contributions to the exponent area. With A_i=R+i, B_i=2R+i, define D(x)=Σ A_i(x_i−y_i), U(z)=Σ B_i z_i. Equality requires

    U(z)−D(x) ≤ L=(R+2)log₂(R+2).

In fact W₁(S)≥2^(ΣS), and W₃(T)≤(n+2)!·2^(ΣT) for n=|T|≤R: expand the product and bound the normalized correction by (1/2)∏(1+2^−e)<1. Here Σ denotes the sum of exponents, and R≥3 guarantees the correction bound.

The map x↦z is injective on R-bit odd x. For completeness, F(x)≡0 mod4, so z fixes g∈{0,1,2}. The values F(x) mod8 are 4 and 0 for x≡1 and 3 mod4 respectively. For two in the same class with ν₂(x−x')=v≥2, multiplication by 3 preserves v, while spreading doubles it. Hence ν₂(F(x)−F(x'))=v+1 from the sole lowest term −3(x−x')(x+x'). Equal F mod M would therefore force either equality or difference M/2, but in the latter case the two floors g cannot agree. At R=3 the same mod-8 computation suffices. This is also the forced-word injection in [SecondWordInjection.md](SecondWordInjection.md).

## Exact carry partition sum, with no independence assumption

On a colliding word, 1≤2^((L+D−U)/(2R)). Apply Hölder to the sum over odd x, with reciprocal exponents b=3/8 and 1−b=5/8. Injectivity gives
Σ_x 2^(−U(z(x))/(2R(1−b))) ≤ ∏_i (1+2^(−4(2+i/R)/5)).
The other factor sums 2^(D/(2Rb)); it may be extended to all R-bit inputs. The low-to-high carry of multiplication by three lies in {0,1,2}; its transfer matrix for a bit with weight t^(x_i−y_i) is

    K(t) = ((1,1,0), (1/t,0,t), (0,1,1)).

The initial row vector selects carry zero, the final column vector is all ones (overflow is discarded), and t_i=2^(4(1+i/R)/3). Direct multiplication gives a positive right eigenvector v(t)=(1,r(t)−1,1) with eigenvalue r(t)=(1+√(1+4(t+t⁻¹)))/2. For these increasing t_i, r_i increases. The final ones vector is ≤v(t_last), and v(t_(i+1))≤[(r_(i+1)−1)/(r_i−1)]v(t_i) coordinatewise. Positivity and telescoping show the whole first sum is at most 3∏r_i (indeed (r_last−1)/(r_first−1)<3). This avoids treating the digit differences as independent or identifying the nonlinear z-map with a random permutation.

## A 64-interval rational certificate

For i/R in [j/64,(j+1)/64), bound t_i at the upper endpoint, and 1+2^(−4(2+i/R)/5) at the lower endpoint. The standalone verifier produces rational upper bounds l_j and z_j with denominator 1,000,000, and checks the three defining inequalities using just integer arithmetic. The upper endpoint t is 2^((65+j)/48), while z is 1+2^(−(128+j)/80); the bound on r follows by testing l²−l≥t+t⁻¹. Floating point only proposes the rational ceilings; exact powers and integer comparisons prove them. The exact product test is

    [∏ (l_j³ z_j⁵)]^100 < 2^(8·64·73).

Each interval contains at most R/64+1 sites. Therefore the product after Hölder is at most 3^(3/8)·2^((73/100)(R+64)). Finally 2^(L/(2R))≤R+2 for R≥3, and the displayed constant 2^52 is conservative. The certificate also reconstructs y and z for 1,020 different literal W₃(T) moments by decoding their ordinary mask one bit at a time; all 1,020 first and second words, including the carry, match and the maps are injective on each tested width. This computation supplements the universal argument.

No checker or signer was called for this ordinary research result.
