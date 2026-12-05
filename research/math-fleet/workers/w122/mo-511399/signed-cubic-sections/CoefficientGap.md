# A power lower bound for the coefficients of any additional input

Let t,s be positive integers satisfying s²=33t²+46t+17 and use the three marked generators and torsion of FiveInputsOnSpecializedGroup.md. There is an absolute C such that, if a point in this subgroup has positive integral original abscissa different from the five marks, then

    t ≤ C M³⁰,    M = max(1, |i|+|j|+|k|).

This holds for any representation of the point by the three signed free generators and rational two-torsion. It uses only the local series, the two-coefficient elimination, and elementary estimates. In particular the exponent 30 does not depend on a bound for a linear form in elliptic logarithms. The numerical constant C has not been evaluated.

## Uniform bounds in both real embeddings

Write K=ℚ(√33), L=i+j/2+k(√33−3)/12 and a=12L. First suppose L≠0. Let n=|a·ā|, a positive integer bounded by C₁M². The two embeddings satisfy |L|≤C₂M and |1/L|≤C₃M/n. In the following lines absolute constants can change between inequalities.

For either embedding the sum of the generator logarithms is z(L+O(Mz²)), with w=z². The analytic generator germs have fixed coefficients and positive convergence radii in both embeddings. Choose |w|≤c/M² with one sufficiently small absolute c. The perturbation O(M|w|) is smaller than |L|/2. The sum stays inside a fixed inverse chart since |z|M≤√c. The inverse local coordinate is comparable in complex modulus to its argument there. The resulting meromorphic abscissa satisfies

    |w x(w)| ≤ C / |L|² ≤ C M²/n².

Write 1/L²=A+B√33, with rational A,B. Both have magnitude at most C M²/n², and C₄ n² A and C₄ n² B are integers for a fixed positive integer C₄. Indeed 1/L²=144 ā²/n² and a lies in ℤ[√33]. Define D=C₄ n² and

    F(w)=D{ x(w) − [A+Bσ(w)]/w },     σ(w)=√(33+46w+17w²).

The pole cancels at zero. In the conjugate germ one takes the conjugate branch of σ; this cancels its pole as well. On a fixed circle |w|=c/(2M²) each germ satisfies |F|≤C M⁴. The factor n² cancels from this estimate. For t,s integral, w=1/t on the positive branch gives F(1/t)∈ℤ whenever x is integral.

## Norm gaps and the first two coefficients

Let uⱼ be the coefficient of wʲ in F. Cauchy's estimate gives |uⱼ|,|ūⱼ|≤Cⱼ M^(4+2j). For j=0,1,2, a fixed positive integer C₅ can be chosen so that

    C₅ n^(j+1) uⱼ ∈ ℤ[√33].

To see this, the three coefficients of the unscaled post-polar series are −2U/L³−1/3−B S₁ and the two explicit expressions in ExactTwoTails.md. The highest inverse powers of L are three, four and five. The positive powers, the linear forms U,V,W, and S₁,S₂,S₃ have fixed denominators. The identity 1/L=12ā/(aā) accounts for each inverse power, while D already contains n². This also treats the three terms involving B.

If u₀ is not an integer, let m₀ be its nearest integer. Taking the norm of C₅n(u₀−m₀) gives |u₀−m₀| ≥ c n⁻² M⁻⁴. For w=1/t≤c/(4M²) the tail after u₀ has magnitude ≤C M⁶/t. Thus t>C M¹⁴ excludes integrality in this case.

Suppose u₀ is an integer, and let j=1 or 2 be the index of the first nonzero remaining coefficient. The nonzero algebraic integer norm gives

    |uⱼ| ≥ c n^(−2j−2) M^(−4−2j).

The tail after uⱼ has magnitude at most C M^(6+2j) t^(−j−1), by the same analytic circle and a geometric series. Its magnitude is smaller than half of |uⱼ|t^(−j) as soon as t>C n^(2j+2) M^(10+4j). The remaining difference from u₀ also has magnitude less than one there, since |uⱼ|≤C M^(4+2j). For j=1 the sufficient power of M is 22 and for j=2 it is 30. Hence integrality requires both coefficients to vanish when t>C M³⁰. ExactTwoTails.md identifies the four linear marked abscissas in this case.

## Torsion and the cancelling line

On the same real chart the off-line free point satisfies x≥c t/M². The only possible translate in the real identity component other than the free point uses the two-torsion involution x↦(t−x)/(1+cx), where here c=12t²+19t+8 is the largest factor coefficient. Its value is strictly below one in the range t>C M³⁰. The other two torsion translates are in the bounded component with negative original abscissas.

On the line L=0 the word is an integer multiple n₀ of the quintic mark, up to sign. For |n₀|≥2 its local logarithm is O(|n₀|t^(−5/2)), and the abscissa is comparable to t⁵/n₀². In the notation of PrimitiveInputs.md the gap

    n₀² x(n₀P) − x(P) + (n₀²−1)/3
      = −(n₀²−1)/(36t) + O(n₀²/t²+n₀⁴/t⁵+n₀⁶/t¹⁰)

holds by the uniform inverse series near infinity. For t>C M³⁰, |n₀|≤M makes this gap strictly between −1/3 and zero, contrary to integrality. The same involution handles its translate; the free generators with |n₀|=1 give the quintic mark and n₀=0 gives torsion. This completes the bound for the full specialized subgroup. The existence of six inputs for some unrestricted triple remains open.

[Two-coefficient elimination](ExactTwoTails.md) · [Uniform specialized-group theorem](FiveInputsOnSpecializedGroup.md) · [Real multiplication series](PrimitiveInputs.md)
