# Exact differential uniformity of the exponent 2Q+3

Let K=GF(Q), Q=2^m, L=GF(Q²), and f(x)=x^(2Q+3)=x N(x)^2, with N the norm L→K. Its differential uniformity is exactly eight for all m≥5. For m=4 it is six. The power is a permutation precisely when 4 does not divide m, because gcd(2Q+3,Q+1)=1 and gcd(2Q+3,Q−1)=gcd(5,Q−1). Scaling the input difference by a nonzero constant rescales the output difference, so it suffices to use input difference one.

The odd m≥5 result and its spectrum were published by Xiong, Yan and Yuan, *On a conjecture of differentially 8-uniform power functions*, Designs, Codes and Cryptography 86 (2018), 1601–1621, DOI [10.1007/s10623-017-0416-7](https://doi.org/10.1007/s10623-017-0416-7). A [later bibliography and table](https://www.aimsciences.org/article/doi/10.3934/amc.2026002) gives the exponent and odd half-degree hypothesis explicitly. No priority claim is made for the even case.

## Images of the relative-trace slices

Choose θ in L with θ²+θ=η∈K and absolute trace Tr(η)=1. Write x=A+Bθ. Then N(x)=A²+AB+ηB², N(x+1)=N(x)+B+1 and the derivative is N(x)^2+(x+1)(B+1)^2. Its imaginary coordinate is t=B(B+1)²; its real coordinate is S_B+L_B(A), where

- S_B=η²B⁴+(B+1)²,
- L_B(A)=U²+(B+1)²U with U=A²+A.

The map A↦U has kernel of size two and image the trace-zero hyperplane. Hence L_B has kernel of size four exactly when B≠1 and Tr(B+1)=0, and size two otherwise. Call a size-four slice heavy. The special B=1 has size-two kernel in every degree.

For nonzero t a fiber of B↦t contains at most three elements, all different from 0,1. If it contains two, it contains a third distinct root, since its cubic P(X)=X³+X+t has derivative X²+1 and does not vanish at 1. For any two roots B,C the relations are

    B²+BC+C²+1=0,     D=B+C is the third root.

Every pair of these slices has intersecting real images, even when both are heavy. In the nondegenerate absolute-trace pairing, the annihilator of Im(L_B) is

    W_B={h∈K : sqrt(h)+(B+1)²h∈GF(2)}.

Indeed, Tr(hU²)=Tr(sqrt(h)U), and the annihilator of the trace-zero hyperplane is GF(2). A nonzero h in W_B∩W_C would give D²h=1 by subtraction. Substitution of h=D⁻² gives D=(B+1)² or D=(C+1)². The first implies C=B²+B+1; substituting it into the two-root relation gives B(B+1)³=0. The second swaps B and C. Both violate t≠0. The annihilators intersect trivially, so the images sum to K and every two affine translates meet. At the intersection the contributions of the two input slices add.

No real value can occur on all three slices. Set h_B=(B+1)⁻⁴. Then h_B∈W_B, hence Tr(h_B R)=Tr(h_B S_B) on its affine image. The logarithmic derivative gives

    Σ (B+1)⁻¹ = P′(1)/P(1) = 0,

where the sum runs over all three roots. Thus Σ h_B=0 and Σ (B+1)⁻²=0. Also Σ [B/(B+1)]⁴=1 because B/(B+1)=1+1/(B+1). Consequently Σ h_B S_B=η², whose trace is one. A common R would give zero for this trace by Σ h_B=0. This proves the upper bound eight for t≠0. For t=0 only B=0,1 participate and each contributes at most four.

## Attaining the bound

For odd m≥5, there exists B≠0,1 with Tr(B)=Tr(1/B)=1. Otherwise inversion sends the trace-one elements other than 1 bijectively onto the nonzero trace-zero elements. On K* this would give the identity 1+Tr(X)+Tr(X⁻¹)=δ₁(X). As functions on K*, both sides have unique polynomial representatives of degree less than Q−1. The right-hand side is 1+X+⋯+X^(Q−2), whereas the left-hand side has at most 2m+1<Q−1 nonzero monomials. This contradiction proves existence. Both remaining roots at t=B³+B belong to K: upon writing C=Bz the quadratic for C becomes z²+z=1+B⁻², whose trace vanishes. Since Tr(C)+Tr(D)=Tr(B)=1, one of C,D also has trace one. Thus this pair of heavy slices counts eight at an intersection.

For even m≥6, take K₀=GF(2^(m/2)). It suffices to find a nonzero split t in K₀. Every resulting B has trace zero in K and Tr(1)=0, so all three are heavy. Here is a direct construction valid in any finite field F of characteristic two of order at least eight. Choose u∈F with u⁴≠u and set a=(u⁴+u)/(u²+u), b=a+1. Both are nonzero; b=(u⁴+u²)/(u²+u)=(u²+u). The linearized polynomial V⁴+aV²+bV has all of 0,1,u,1+u as roots. Its three nonzero roots v therefore solve v³+av=b. Dividing v by c with c²=a gives three roots of B³+B=b/c³≠0. For F finite the square root c exists uniquely. Transversality now gives eight. For m=4 any B∈GF(4) outside {0,1} satisfies Tr(B)=Tr(B⁻¹)=0 and yields three distinct roots in K, at least one heavy, so the same argument gives six as a lower bound. The spectrum formula in [SPECTRUM.md](SPECTRUM.md) gives six exactly, as does the exhaustive table in the adjacent JSON.

## Finite replay

The independent Python enumeration uses a primitive polynomial found by its full multiplicative period and the first base-field η of trace one. For m=4,…,12 it evaluated the derivative at all 22,369,536 inputs (using equality within each translated pair), reconstructed the complete output distributions, and verified that every nonzero-t slice pair meets in exactly the product of the two image sizes divided by Q. The exact maxima were 6 for m=4 and 8 at every m=5,…,12. See check.py and check.json for every modulus, choice of η, maximum witness and spectrum.
