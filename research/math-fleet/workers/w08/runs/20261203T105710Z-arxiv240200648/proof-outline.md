# Generic count of critical Möbius transformations

The registered theorem for arxiv-2402.00648 asks for the full count for each n ≥ 4 and generic real data X,y. Every critical transformation is evaluated over the complex numbers and is represented by the normalization in which its first nonzero matrix entry is 1. Duff and Rydell state the result as Conjecture 7.6(1). The following is a mathematical proof outline. No Lean proof or checker verdict exists in this scout checkpoint.

## Eliminate the linear coordinates

Write D=n−2, P(t)=∏ᵢ(t−Xᵢ), Uᵢ=P/(t−Xᵢ) and Wᵢ=Uᵢ−P′/n. The identity ∑Uᵢ=P′ gives ∑Wᵢ=0. Every Wᵢ has degree at most D. Put L=∑yᵢWᵢ and Q=∑Wᵢ². Differentiating the product gives Q=((n−1)/n)(P′)²−PP″.

In the open chart t finite and P(t)≠0, the values of a Möbius map at the Xᵢ take the form α+βWᵢ(t), where β≠0. This is an invertible change of coordinates from the usual α₀+β₀/(t−x) chart since P(t)≠0. For distinct Xᵢ, the normalized matrix representative of these data is unique. The four original directional equations are equivalent to orthogonality of the residual to 1, W and βW′. The scaling direction of the matrix has zero derivative. This equivalence can be checked algebraically using the invertible changes of coordinates and the chain rule, or directly by expanding the four derivatives.

The intercept equation gives α=mean(y). The other linear normal equation is βQ=L. If Q(t)=0, it forces L(t)=0, an exceptional common root excluded below. Otherwise β=L/Q, so invertibility requires L≠0. Finally the pole equation is βQ′/2−L′=0. Thus each remaining critical point corresponds bijectively to one root of H=2L′Q−LQ′, subject to PQL≠0.

For an infinite pole use s=1/t and the vector Vᵢ(s)=sᴰWᵢ(1/s). It extends polynomially to s=0 with Vᵢ(0)=Xᵢ−mean(X). The parametrization α+βVᵢ extends across zero as a regular affine chart on the Möbius group near affine nonconstant maps. For instance, write Vᵢ(s)=s⁻¹[∏ⱼ(1−sXⱼ)/(1−sXᵢ)−meanⱼ(∏ₕ(1−sXₕ)/(1−sXⱼ))]. The common constant term cancels. With L*=sᴰL(1/s), Q*=s²ᴰQ(1/s), the critical polynomial in this chart is H*=2(L*)′Q*−L*(Q*)′=−s^(3D−2)H(1/s). Therefore its value at zero is minus the top coefficient of H. Require lc(Q)≠0 and deg H=3D−2 to rule out every affine critical point. Pay attention to the original first-nonzero normalization only after constructing the projective class.

## Produce a nonzero genericity certificate

Use the product of leading coefficients, discriminants and resultants enforcing distinct Xᵢ, deg Q=2D, Q squarefree, deg L=D, deg H=3D−2, H squarefree, and H coprime to P,Q,L. Include Res(L,Q) to exclude singular normal equations. Each is a real polynomial in the input after clearing fixed positive integer denominators.

The following simultaneous complex specialization proves the product nonzero. A nonzero polynomial over the reals remains adequate for generic real inputs even if the witnessing point is complex.

1. Let P=P₀+c with P₀=tⁿ+tⁿ⁻¹+t. For A=((n−1)/n)(P₀′)²−P₀P₀″ and B=P₀″, we have Q=A−cB. The only roots of B=(n−1)t^(n−3)(nt+n−2) are 0 and −(n−2)/n. At them P₀′ is respectively 1 and 1+(−(n−2)/n)^(n−2), both nonzero. Hence A and B are coprime. Expanding the highest coefficients gives deg A=2n−4 with coefficient (n−1)/n, and deg B=n−2. The nonconstant quotient A/B has finitely many finite critical values because A′B−AB′ is a nonzero polynomial in characteristic zero. A generic c avoids those values and the finite values −P₀(z) with P₀′(z)=0. Thus P and Q both have simple roots and the required exact degrees. Label the complex roots of P as Xᵢ.
2. For distinct Xᵢ the Uᵢ form the Lagrange basis of degrees at most n−1 (up to the invertible scalars P′(Xᵢ)). Their common coefficient in degree n−1 is 1. Thus every L of degree ≤n−2 is in their span with coefficients summing to zero. The same coefficients represent L as ∑yᵢWᵢ.
3. Write Q=q t²ᴰ+r t^(2D−1)+… with q≠0. Choose s with Q′(s)≠0 and r+2Dsq≠0. Set L₀=(t−s)ᴰ and H₀=2L₀′Q−L₀Q′. Its coefficient in degree 3D−2 equals r+2Dsq and the term in degree 3D−1 cancels. At every zero of Q′, Q is nonzero and L₀′ is nonzero, so gcd(H₀,Q′)=1. Because 3D−2>2D−1 for D≥2, H₀/Q′ is nonconstant. Its finite critical values form a finite set. For generic c, L=L₀+c and H=H₀−cQ′ have the required degrees and H is squarefree by the same pencil argument as in step 1.
4. Further exclude c=0 to keep L squarefree, and c=−L₀(z) for each root z of Q. At a root of Q, H=−LQ′≠0. At a root of L, H=2L′Q≠0. At each root of P with Q′≠0 exclude c=H₀(z)/Q′(z). At a root of P with Q′=0 the already proved coprimality forces H₀(z)≠0. All exclusions are finite. By step 2 choose y realizing this L.

For any real specialization where the resulting certificate is nonzero, the fundamental theorem of algebra gives precisely 3D−2 distinct complex roots of H. The charts above identify this finite set with the subtype of normalized critical matrices in the registered statement. Since 3D−2=3n−8, this gives the requested nonempty equivalence to Fin (3*n−8).

## Source and scope

Canonical path is statements/arxiv-2402.00648.lean, blob d36d19e8f13fdb24a23978bef5002e9f14edfa58 at c159b6b3554cb9bd29d0f41040da1415c4d17f0f. Source is https://arxiv.org/abs/2402.00648. Version 2 labels the displayed formula Conjecture 7.6(1).

The proof uses univariate polynomial derivatives, simple roots, Wronskians, resultants and Lagrange interpolation. The formal effort includes the generic certificate over an arbitrary finite input type and equivalence between the two pole charts and the registered directional equations. Independent review supplied the simultaneous full-degree choice L₀=(t−s)ᴰ.
