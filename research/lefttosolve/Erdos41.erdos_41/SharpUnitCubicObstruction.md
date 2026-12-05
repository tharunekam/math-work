# Every infinite B₃ sequence exceeds the unit cubic deadline

Let a₁<a₂<⋯ be any infinite sequence of nonnegative integers with unique unordered three-term sums, allowing repetitions. Then

$$
\limsup_{n\to\infty}\frac{a_n}{n^3}\ \geq\ \frac{B(1/4,1/4)^2}{54}
=\frac{\Gamma(1/4)^4}{54\pi}
=1.018546047114\ldots\ >\frac{509}{500}.
$$

Consequently the tree of finite increasing integer B₃ rows satisfying aᵢ≤i³ at every rank has finite height. The explicit row in `SingerCubicTwenty.md` shows that its height is at least twenty. The proof below gives the asymptotic obstruction and an exact rational separation. It does not specify the last possible rank. The Erdős problem asks for an infinite limsup.

## Weighted pair estimate at a cubic cap

Write D for the limsup; if D is infinite there is nothing to prove. For ε>0 choose the real scale Lₙ=(D+ε)n³. Apart from finitely many fixed indices, aᵢ≤(D+ε)i³. In particular the first n points, rescaled by Lₙ, eventually lie in [0,1].

For a bounded continuous nonnegative rank weight b on [0,1], give the point aᵢ/Lₙ mass wᵢ=b(i/n)/n. Pass to a weakly converging subsequence of these measures and call the limit ν. Its pair-sum measure ν∗ν has an L² density g with

$$
\|g\|_2^2\leq 2(D+\varepsilon)\int_0^1 b(u)^4\,du.                  \tag{1}
$$

Here b may be specified by rank before taking any limit. To see (1), use the fixed-coordinate bound of `WeightedQuarticTangents.md`: at each nonzero integer displacement the sum of wᵢwⱼwₖwₗ over primitive aᵢ+aⱼ−aₖ−aₗ at that displacement is at most 2Σwᵢ⁴. Any choice of one position and its fixed value has at most two primitive completions, so Hölder gives this bound. Shared-coordinate quadruples have total weight Oᵦ(1/n), because there are at most 4n³ of them. Every zero-displacement quadruple shares a coordinate by B₂. In a normalized interval of length h the number of lattice sites is at most hLₙ+1. Since n³Σwᵢ⁴ tends to ∫b⁴, the limiting signed fourfold convolution has density bounded by the right side of (1). Its Fourier transform is the nonnegative function |ν̂|⁴. Gaussian approximate identities at zero give ∫|ν̂|⁴ bounded by the same constant, and Plancherel yields (1).

## Transport the cubic deadline to a positive test

For bounded continuous nonnegative decreasing test functions φ on the nonnegative line, the coordinatewise inequality aᵢ/Lₙ≤(i/n)³ gives

$$
\int \phi\,g\ \geq\ \int_0^1\!\int_0^1 b(u)b(v)\phi(u^3+v^3)\,du\,dv.
$$

The ranks preceding eventual cubic control have total mass Oᵦ(1/n). All the other summands satisfy the comparison term by term. The model double sum is a Riemann sum. Thus Cauchy-Schwarz with (1) proves the transference inequality

$$
\left[\int_0^1\!\int_0^1 b(u)b(v)\phi(u^3+v^3)\,du\,dv\right]^2
\leq 2(D+\varepsilon)\left(\int_0^1 b^4\right)\left(\int_0^\infty \phi^2\right).       \tag{2}
$$

Only the finite integrals in (2) remain; the auxiliary limit ν can depend on b. Bounded monotone truncations give this inequality for b(u)=u⁻ᵅ with 0<α<1/4. The integrals of b⁴ converge. Nonnegative decreasing lower-semicontinuous L² tests are obtained by monotone approximation from below by bounded continuous decreasing tests.

## The near-critical rank weight

Put β=(1−α)/3, so 1/4<β<1/3. Under the map u↦u³ the weighted Lebesgue measure b(u)du has density x^(β−1)/3 on (0,1). For 0<t<1 its pair sum has density

$$
h(t)=\frac{1}{9}\int_0^t x^{\beta-1}(t-x)^{\beta-1}\,dx
     =\frac{B(\beta,\beta)}{9}\,t^{2\beta-1}.
$$

Take φ(t)=h(t) on (0,1) and zero for t≥1, with the lower-semicontinuous extended value at 0. This is a decreasing L² test. For explicit continuous approximation one can truncate the height and multiply by a continuous decreasing cutoff that rises pointwise to 1 on [0,1) while staying zero at and above 1. The model double integral on the left before squaring is exactly ∫₀¹h². Hence (2), ε↓0, and ∫₀¹b⁴=1/(1−4α) imply

$$
\frac{B(\beta,\beta)^2}{81(4\beta-1)}
=\int_0^1 h(t)^2dt
\leq \frac{2D}{1-4\alpha}
=\frac{2D}{3(4\beta-1)}.
$$

It follows that D≥B(β,β)²/54. Let β decrease to 1/4 and use continuity of the beta integral. The beta-gamma identity gives the displayed constant.

## An integer certificate of strict separation

By symmetry and the positive Taylor coefficients of (1−x)⁻³⁄⁴, for every m≥0,

$$
B(1/4,1/4)\geq 2^{3/4}R_m,
\qquad
R_m=4\sum_{j=0}^m\frac{(3/4)_j}{j!\,2^j(4j+1)}.
$$

This follows by integrating the partial series on [0,1/2]. With just m=2, R₂=2099/480 and

    8·2099⁴ − 54²·480⁴ = 495249052808 > 0.

For the stated rational bound, m=6 gives R₆=76625940247/17380147200. Direct integer multiplication yields

    8·76625940247⁴·500² − 54²·17380147200⁴·509²
    = 15299294612245530737180349864359261098562000000 > 0.

All quantities are positive, proving B(1/4,1/4)²/54>509/500 without a floating-point evaluation. The attached verifier derives the coefficients and checks both integer margins. `UnitCubicSeparation.lean` contains source for the integer separation certificates; a pinned kernel receipt is pending.

## Finite height and relation to earlier bounds

Every node of the unit-deadline tree has finitely many children. If there were rows of unbounded length, König's infinity lemma would give an infinite increasing path. The union is B₃ since every six-term equality lies inside a finite prefix. The preceding theorem excludes that path. The same reasoning applies to every rational deadline below B(1/4,1/4)²/54. It also proves that every infinite B₃ sequence violates aᵢ≤(509/500)i³ infinitely often.

The underlying unrestricted finite-set/autoconvolution method goes back to Green. White's published Corollary 1.2 obtains the finite-set inequality σ₃(1)≤(2/0.574636066)^(1/3), using an optimal autoconvolution lower bound. Here the additional ordered rank deadlines constrain the entire pair-sum distribution, and the rank weight approaches the fourth-integrability threshold. White's paper is available at https://doi.org/10.4153/S0008439523000565 . The asymptotic argument above is a mathematical proof in this note. Kernel verification of the full analytic implication remains open.
