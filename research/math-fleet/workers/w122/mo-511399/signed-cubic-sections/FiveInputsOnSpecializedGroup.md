# Five integral inputs in the specialized generic group on all sufficiently large Sadowski fibers

Let t,s be positive integers satisfying s²=33t²+46t+17. Write b=12t+7, c=12t²+19t+8, and let Γₜ be the subgroup generated on the rational curve y²=(1+x)(1+bx)(1+cx) by the specialized generic rational sections. There is a constant t₀ such that for every t>t₀ the positive integral abscissas of points of Γₜ are exactly

    t, 4t+1, (21t+13−3s)/2, (21t+13+3s)/2,
    (16t²+20t+5)(144t³+276t²+157t+24).

Both the free word and the abscissa may vary without a height bound. The group includes the full rational two-torsion. The finite parameter threshold is not evaluated here. A fiber may have rational points outside Γₜ, including at a rank jump or if the specialized sections span a proper subgroup of finite index.

## 1. A uniform bound for the free word of an integral input

Use the three sections Q,R,L with abscissas t,4t+1,(21t+13+3s)/2. They generate the same group with two-torsion as the basis at 0,4t+1,(21t+13+3s)/2, because Q is the translate up to sign of the point at 0 by the two-torsion T at the monic root −b. Choose the signs of Q,R,L to have positive ordinates on the positive real branch. All three belong to the real component of the identity. For a positive input its two-torsion translation is either 0 or T, since the other two translations lie on the bounded real component. Let M=max(1,|i|,|j|,|k|) for the coefficients at Q,R,L, and put H=max(2,log t).

There are constants C,D, independent of this point and of t, such that M≤CHᴰ for every positive integral input on every sufficiently large fiber. We give the details as control of the varying word is essential. Work on the rational integral short equation from DivisibleSections.md. Its coefficients and the numerator and denominator of j have polynomial height in t. Each chosen generator has canonical height O(H). The specialized height Gram matrix has least eigenvalue at least cH by Silverman's specialization theorem and positivity of the generic matrix. This applies uniformly to all words by convergence of the six matrix entries. Torsion does not affect the height. Thus the target has canonical height at least cM²H for any nonzero free word.

On the rational short model the height difference between twice the canonical height and the abscissa height is O(H) uniformly in the point. For example the duplication abscissa is a fixed-degree rational map with resultant and coefficients of logarithmic height O(H). The upper and lower height inequalities for that map telescope on repeated duplication. Since the target has positive integral original x, its short abscissa is positive integral and at most a fixed polynomial in t times (1+x). Consequently log x≥c₁M²H−C₁H.

Apply David's lower bound to the real elliptic logarithms of the three generators and the primitive real period, as in the appendix of Stroeker and Tzanakis. The period term has denominator at most two from T and numerator O(M), by choosing principal real logarithms. The real logarithm of the target is nonzero. The theorem applies to the specified rational points; they need only generate the subgroup being studied. For clarity, in the cited appendix take its parameter 𝓔=e. Each of its four height bounds Aᵢ may be chosen O(H): the curve and point heights are O(H), and the period ratio term also has that bound. The lattice is rectangular. In a reduced basis the real period is at most |ω₁| Im τ, up to an absolute factor. The reduced Im τ is O(1+log⁺|j|)=O(H) by the q-expansion of j in the cusp and boundedness away from the cusp. Each principal real logarithm has magnitude at most the real period. Thus the appendix permits log B=O(H+log(2+M)) and its product of four height bounds is O(H⁴).

For the upper bound on the target logarithm, the original real integral, up to a factor polynomial in t or its reciprocal under scaling, is at most 1/√x. Indeed the normalized integral is ∫ₓ^∞ du/[2√((u+1)(u+1/b)(u+1/c))]. The cited lower bound consequently gives, with absolute exponents and constants independent of the word,

    M²H ≤ C₂H+C₂H⁴(H+log(2+M))(H+log log(3+M))⁵.

Bounding both parenthesized terms by a constant times H(1+log(2+M)) and using (1+log(2+M))⁶=O(M) proves the required polynomial bound. These estimates use the rational short model in David's theorem; only the real logarithmic integral is rescaled. [David's bound as stated by Stroeker and Tzanakis, appendix](https://users.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf#page=16) · [Silverman's specialization theorem](https://swc-math.github.io/aws/2024/2024SilvermanNotes.pdf#page=59) · [The generic group and height pairing](../sadowski-rational-sections/SadowskiSections.md)

## 2. The logarithms near infinity

Set z=t⁻¹ᐟ², w=z², K=ℚ(√33), and σ(w)=s/t=√(33+46w+17w²), with positive value at zero. Divide the original ordinate by √(bc) over the reals. For x>0 put q=1/√x. The signed local logarithm at the smooth point at infinity is, up to a common choice of sign,

    ℓ(q)=∫₀ᑫ [(1+v²)(1+v²/b)(1+v²/c)]⁻¹ᐟ² dv.

The integrand and inverse local logarithm are analytic on fixed complex neighborhoods of q=0, w=0, since 1/b and 1/c are analytic there. For each of the three generators ℓᵢ=z fᵢ(w) with fᵢ analytic with coefficients in K. Their respective constant terms are 1, 1/2, (√33−3)/12. In particular L(v)=i+j/2+k(√33−3)/12 is the constant term for the free word v=(i,j,k).

The kernel of L on integer words is the line through (1,−2,0). Its generator, up to sign, is the quintic mark. This follows from the exact group-law identity identifying one of Q±2R with that mark and from cancellation of the leading logarithm on the quintic mark. On this line the result for multiples of the quintic mark in PrimitiveInputs.md excludes every |i|≥2 when there is no translation. A T translate also gives no positive integer: the quintic abscissa of i times this mark has size comparable to t⁵/i² for all 1≤|i|≤CHᴰ by the same local expansion, and the translation sends x to (t−x)/(1+cx). Only the quintic mark survives on this line.

Suppose henceforth L(v)≠0. Its quadratic conjugate has magnitude O(M), and its algebraic norm is a nonzero rational with bounded denominator. Hence |L(v)|≥c₂/M, and the same estimate holds for its conjugate. For |z|≤c₃/M, the sum of the three signed generator logarithms is z(L(v)+O(Mz²)). By shrinking c₃ the parenthesis stays bounded away from zero by |L(v)|/2 and the whole logarithm remains in a fixed inverse chart. This proves that the abscissa xᵥ of the free sum has a Laurent germ in w with just a simple pole and leading coefficient 1/L(v)². On that disk |z² xᵥ|≤C₃ M². For the actual large positive parameters the abscissa is at least c₄ t/M², from the upper bound on the logarithm and its local inverse. A T translate then has abscissa at most t/(c xᵥ)<1 uniformly. We may restrict to the free sum.

## 3. Uniformly detecting a nonconstant remainder

Regard i,j,k temporarily as indeterminates. All Laurent coefficients of xᵥ belong to the Noetherian ring

    K[i,j,k,1/(L(v)·conjugate(L(v)))].

Indeed the coefficients of the generator logarithms belong to K, the logarithm of the free sum is linear in i,j,k, and the inverse local logarithm has coefficients in K as a series at w=q=0. Its linear term in q is one. Passing from the inverse parameter to the coordinate by taking the inverse square requires only division by L(v). These identities hold under every integer specialization with L(v)≠0.

Write 1/L(v)²=A(v)+√33 B(v), using the conjugation that fixes i,j,k. Both A and B are rational functions over ℚ in the displayed localization. Subtract A(v)t+B(v)s. The remainder has the expansion

    Fᵥ(w)=α(v)+b₁(v) w+b₂(v) w²+⋯

in the same ring. For each integer word, the two subtracted coefficients have a common positive denominator Dᵥ≤C₄ Mᶜ, with a fixed exponent. Each fixed Laurent coefficient and both its conjugates have algebraic logarithmic height O(log(2+M)). These bounds follow by evaluating fixed rational functions of bounded degree at integer vectors; the localized denominators are nonzero with the preceding norm lower bound.

The ideal generated by all bⱼ, j≥1, is generated by its first J coefficients for some finite J, by the ascending chain condition. If the first J vanish at a word then every tail coefficient vanishes there. In that case the genuine rational abscissa of that fixed section agrees as a germ, and hence as a function on the conic, with A(v)t+B(v)s+α(v). It has no poles at finite parameters. The complete generic regular-abscissa classification gives exactly the five marked positive possibilities, along with zero and −1.

For every other word, let h≤J be its first nonzero tail index. If xᵥ is integral then DᵥFᵥ must be integral, since t and s are integral. If Dᵥα(v) is not an integer its distance from every integer is at least C₅ M⁻ᶜ¹, by the quadratic norm bound and the fixed-degree height estimate. Otherwise Dᵥbₕ(v) is nonzero with absolute value at least C₆ M⁻ᶜ² by the same argument. The analytic estimates are uniform: the bound on z²xᵥ, the polynomial size of A,B and Cauchy's bound on a circle |z|=c₃/(2M) show that, after any fixed J terms, the tail at w=1/t is O(Mᶜ³ w^(J+1)). The same estimate holds on truncating at any h≤J with a single exponent enlarged if needed. Multiplication by Dᵥ costs another fixed power of M.

Since M≤C Hᴰ, every such power is negligible compared with t. In the first case the remainder is too close to Dᵥα(v) to be integral. In the second its difference from that integer is strictly nonzero, with the sign of its first nonzero term, and has magnitude less than one. This excludes every nonregular word uniformly. The five stated marks are positive integral points of Γₜ and have distinct abscissas for large t. This completes the proof.

## Exact checks

The first-tail script uses the expansion of ℓ(z r)/z through order w², including the quadratic-conjugate polar subtraction. At radius 12, its first nonconstant coefficient vanishes on just four of the 1,308 off-line words up to sign. They are the four linear marks. Four more words lie on the cancelling line. A separate implementation computes chord-law abscissas as rational functions of the conic parameter m, differentiates the pole-subtracted coordinate with respect to 1/t at m=√33, and compares the exact two rational components with the independent elliptic logarithm formula. All 186 off-line words through radius six agree.

The ideal argument establishes existence of a uniform cutoff without requiring these finite searches to determine J or to exhaust the Mordell–Weil group. This is a mathematical proof using the cited height theorems and the earlier generic regular-section classification. The full theorem has not been formalized in Lean.

    python conic_log_jet.py 12
    python verify_conic_log_jet.py 6
