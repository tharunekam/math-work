# The five positive inputs exhaust the saturated generic group

For positive integers t,s with s²=33t²+46t+17 put b=12t+7, c=12t²+19t+8 and Eₜ: y²=(1+x)(1+bx)(1+cx). Use the group law with origin at infinity. Let Vₜ be the rational vector space spanned by the sections with abscissas t, 4t+1, and (21t+13+3s)/2 in Eₜ(ℚ)⊗ℚ. For every sufficiently large such t, the positive integral abscissas of all rational points whose image belongs to Vₜ are exactly

    t, 4t+1, (21t+13−3s)/2, (21t+13+3s)/2,
    (16t²+20t+5)(144t³+276t²+157t+24).

In particular every sufficiently large fiber of rational rank three has exactly five positive integral abscissas on its entire rational curve. On any sufficiently large fiber a sixth input forces an independent fourth rational point. This removes the possible finite-index enlargement of the group in FiveInputsOnSpecializedGroup.md. The theorem gives neither the value of the parameter threshold nor a classification of points independent of the three sections.

## Bounding a rational word and its denominator

Put H=max(2,log t). Constants and fixed powers in the proof are uniform in the fiber and the input. Let Q₁,Q₂,Q₃ be the signed points at the three specified abscissas, oriented to have positive logarithms near infinity. All three abscissas are comparable to t. Their canonical height Gram matrix has eigenvalues between c₁H and c₂H for large t by the specialization argument in FiveInputsOnSpecializedGroup.md.

Every nontorsion rational point has canonical height at least c₃ H⁻⁸. Indeed the minimal discriminant has absolute value at most a fixed power of t from the integral polynomial model. It is divisible by 2 here, as also follows directly from the minimal model computation in DivisibleSections.md. The conductor is at least two, so the Szpiro ratio is at most C H. Petsche's Theorem 2 now gives the indicated bound. The order of the rational torsion subgroup is also polynomial in H, either by Proposition 8 of the same paper or by the rational torsion theorem.

In the Euclidean space of the height pairing consider the preimage of Vₜ modulo torsion. Distinct lattice points are at distance at least c₄ H⁻⁴. Each coset modulo the marked lattice has a representative in its fundamental parallelepiped, of diameter O(√H). Packing disjoint balls of radius c₄ H⁻⁴/2 about these representatives in dimension three gives a polynomial upper bound in H for the index. Multiplying that index by the order of rational torsion gives an integer d≤C Hᴬ such that every rational P in the stated saturation satisfies

    dP = v₁Q₁+v₂Q₂+v₃Q₃,        v∈ℤ³.

If x(P) is a positive integer, the numerator vector also satisfies |v|≤C Hᴮ. Here are the changes needed in the elliptic-logarithm argument for integral words. The canonical height of P is bounded below by c|v|²H/d²; the comparison with the height of its integral short-model coordinate gives log x(P)≥c|v|²H/d²−CH. Replace P by −P to use the positive real integral ℓ(P). This logarithm is ≤1/√x(P) on the real normalized model. The nonzero linear form to which one applies David's theorem on the rational short model is d times the logarithm of P. Its coefficients are v₁,v₂,v₃ and an integer period coefficient k with |k|≤C(d+|v|), since all four underlying logarithms are principal. The scale conversion between the real and rational short models costs O(H) in logarithmic magnitude. Using the same four height bounds O(H) from FiveInputsOnSpecializedGroup.md, the two inequalities give

    |v|²H/d² ≤ C H + C log(2d)
                  + C H⁴ (H+log(2+d+|v|))(H+log log(3+d+|v|))⁵.

Since d is polynomial in H and a fixed power of log(2+|v|) is O(1+|v|), this bounds |v| polynomially in H. The zero vector already satisfies this bound. The result uses an ordinary lower bound for linear forms, with no assumption on the full Mordell–Weil rank. [Petsche, Theorem 2 and Proposition 8](https://nyjm.albany.edu/j/2006/12-16p.pdf) · [David's bound in Stroeker and Tzanakis](https://users.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf#page=16) · [Previous specialization and model estimates](FiveInputsOnSpecializedGroup.md)

## Eliminating the nonzero real-period coefficient

Normalize the real ordinate by √(bc), leaving x unchanged. Write Ω for the complete real period in the logarithm ℓ(x)=∫ₓ^∞ du/(2√((u+1)(u+1/b)(u+1/c))). Then

    d ℓ(P)= Σ vᵢ ℓ(Qᵢ) + k Ω.

For x≥1 the two extra factors (1+1/(bu))⁻¹ᐟ²(1+1/(cu))⁻¹ᐟ² differ from one by O(1/(tu)) uniformly for u≥x. Integration against 1/(2u√(1+u)) gives

    ℓ(P)=log ηₓ + O(1/(t x³ᐟ²)),     ηₓ=(1+√(x+1))/√x.

In particular each ℓ(Qᵢ)=O(t⁻¹ᐟ²). With e₁=−1/c, e₂=−1/b, e₃=−1, the complementary modulus satisfies k′²=(e₁−e₂)/(e₁−e₃)=(12t)⁻¹(1+O(1/t)). The real period is 2K(√(1−k′²))/√(1−1/c). The standard expansion K=log(4/k′)+O(k′² log(1/k′)) therefore gives

    Ω=log(192t)+O(H/t).

Set u=33t+23+s√33. It has norm −32 and is 66t+O(1). Hence g=(32/11)u satisfies Ω=log g+O(H/t), and its norm is −32768/121. Put ε=23+4√33. One has u=γεʲ with j=O(H) and γ in a finite positive set independent of t. Indeed divide by powers of ε until √32≤γ<ε√32. Writing γ=A+B√33, this gives A≥0, B>0, A²−33B²=−32, and 23A<132B by multiplying by ε⁻¹. Thus 33B²<529·32; the possible pairs are (1,1),(10,2),(34,6),(109,19).

If k≠0 then d/√x≥Ω−o(1), giving x≤C d². Thus log(x+1)=O(log H). The winding relation and the two real estimates now yield

    |d log ηₓ − k log((32/11)γ) − j k log ε| ≤ C Hᶜ / √t.

The three positive algebraic bases lie in ℚ(√x,√(x+1),√33), of degree at most eight. Both fixed bases range over a finite set. The logarithmic height of ηₓ is O(log(2+x))=O(log H); the three integer coefficients are polynomial in H. Matveev's lower bound for a nonzero linear form in ordinary logarithms is at least exp(−C(log H)²) here. This is incompatible with the displayed upper bound for large H. Equivalently one may apply the multiplicative version to the exponential minus one, which differs from the small logarithm by a factor tending to one. [Real periods](https://dlmf.nist.gov/23.6#E17) · [Complete elliptic integral expansion](https://dlmf.nist.gov/19.12#E1) · [Matveev's estimate, Theorem 3](https://www.numdam.org/item/10.5802/jtnb.642.pdf#page=17)

An exact relation would say ηₓᵈ=gᵏ. If x+1 is not a square there is an automorphism of ℚ(√x,√(x+1)) fixing √x and negating √(x+1). For nonsquare x this uses the independence of the two square classes, by coprimality of consecutive integers. The relative norm of ηₓ is −1, so its absolute norm has magnitude one, also in the compositum with √33. The absolute norm of g there has magnitude (32768/121) to a positive integer power. If x+1=a² instead, ηₓ²=(a+1)/(a−1) is rational. The element g²ᵏ cannot be rational for k≠0, since g≍t and its conjugate has magnitude O(1/t). Both cases contradict an exact relation. Therefore k=0.

## Taking fractional words in the inverse chart

Let p=v/d. Now ℓ(P)=Σ pᵢℓ(Qᵢ) as honest real numbers. Numerators and denominators of all pᵢ are polynomial in H. There is no freely chosen division branch left. For w=1/t and z=√w the germ on the right is z(L+Uw+Vw²+Ww³+⋯), with L=p₁+p₂/2+(√33−3)p₃/12 and coefficients in ℚ(√33). When L≠0, both |L| and its conjugate are bounded below by H⁻ᶜ up to constants. This follows by taking the integer norm of 12dL and bounding both conjugates above by a power of H. The estimates on both embeddings in CoefficientGap.md apply on a complex disk |w|≤c H⁻ᶜ after enlarging the fixed exponent, since the coefficients of the word are polynomial in H. In particular the inverse abscissa has just its simple pole there, and the size of wx is polynomial in H.

Write 1/L²=A+B√33 with A,B rational. Clear the rational denominators of A,B by a positive D polynomial in H. The germ F=D(x−At−Bs) is analytic at zero, polynomially bounded on a circle of radius c H⁻ᶜ. It takes an integer value at 1/t whenever x is integral. Its constant coefficient and first two further coefficients are fixed rational functions over ℚ(√33) in p with denominators involving only powers of L and its conjugate and fixed constants. Their denominators and both embeddings are bounded by a polynomial in H. The norm gives a lower bound c H⁻ᶜ for the distance of the constant from a nearest integer when this distance is nonzero, and for the absolute value of either nonzero tail coefficient. Cauchy's estimate bounds the remainder after index i≤2 at w=1/t by O(Hᶜ t⁻ⁱ⁻¹). Since every power of H is o(t), integrality forces an integer constant and vanishing of the first two tails.

The elimination in ExactTwoTails.md holds for rational inputs p as well. In the rational leading-coefficient case 20L²=59 has no rational solution. In the quadratic case, writing L=l+m√33, the slope equations force l²=1/16, m²=1/144. The four sign choices give distinct marked words and all are already accounted for. The surviving four words up to overall sign are (1,0,0), (0,1,0), (0,0,1), (1,−1,1).

If L=0, p=r(1,−2,0) with r a rational of denominator dividing d. The logarithm of the primitive word is, up to sign, the small logarithm of the quintic mark P₅; their generic chord identity and local additivity hold near zero. The case r=0 is incompatible with ℓ(P)>0, and r=±1 gives the mark. Otherwise |r| and |1/r| are polynomial in H and |r²−1|≥d⁻². The inverse expansion at rℓ(P₅), applied directly to the real chart, gives

    r²x(P)−x(P₅)+(r²−1)/3
       = −(r²−1)/(36t) + O((1+r²)/t²+(1+r⁴)/t⁵+(1+r⁶)/t¹⁰).

This follows by subtracting the expansions in PrimitiveInputs.md and is an analytic identity for real r with |rℓ(P₅)| small. The main term dominates its error because all displayed powers and the inverse of |r²−1| are polynomial in H. Its absolute value lies strictly between zero and 1/(3d²). The left belongs to (3d²)⁻¹ℤ when x is integral. This excludes the last possible additional point. The five displayed abscissas themselves are positive, distinct for large t, and represented by genuine sections. [Two-tail equations](ExactTwoTails.md) · [Coefficient and remainder estimates](CoefficientGap.md) · [Quintic multiplication expansion](PrimitiveInputs.md)

The proof above is mathematical prose; it has not been kernel-checked end to end. The companion JavaScript verifies the four Pell representatives with exact arithmetic and their first 128 unit steps. It also compares the period expression with an AGM evaluation at seven small fibers. Those numerical comparisons are checks on the normalization and play no role in the proof.
