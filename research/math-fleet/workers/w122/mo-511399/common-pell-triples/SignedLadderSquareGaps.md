# The unshifted Pell inputs and two exact square gaps

Let 0<a<b, N²=ab+1, λ=N+√(ab) and Δ=b−a. Write λⁱ=Tᵢ+Sᵢ√(ab) for every signed integer i and put Lᵢ=Sᵢ+Sᵢ₊₁, Wᵢ=Tᵢ+Tᵢ₊₁. Let Pᵢ=Tᵢ+aSᵢ, Qᵢ=Tᵢ+bSᵢ, uᵢ=(Pᵢ²−1)/a, wⱼ=Nuⱼ+PⱼQⱼ and cⱼ=a+b+2(N+1)wⱼ. In any primitive normalization by a common divisor g, the height g uᵢ makes the first two factors squares, so only 1+cⱼuᵢ remains to test.

## Two integer factorizations

The Pell norm gives uᵢ=Sᵢ(2Tᵢ+(a+b)Sᵢ) and
cⱼ=Lⱼ((a+b)Lⱼ+2Wⱼ). Put t=Tᵢ, s=Sᵢ, l=Lⱼ and w=Wⱼ. Since Lⱼ₋ᵢ=tl−sw and Lᵢ₊ⱼ=tl+sw, setting H=(a+b)sl+Lᵢ₊ⱼ gives
```text
1+cⱼuᵢ = H²+1−Lⱼ₋ᵢ².
```
Indeed H−Lⱼ₋ᵢ=s((a+b)l+2w) and H+Lⱼ₋ᵢ=l(2t+(a+b)s).

For the complementary index sum, define
```text
M=(a+b)Lᵢ₊ⱼ+2Wᵢ₊ⱼ
 =(a+b)(tl+sw)+2(tw+absl),       G=M+Δ²sl.
Δ²(1+cⱼuᵢ)=G²+Δ²−M².
```
This follows from G−M=Δ²sl and G+M=(2t+(a+b)s)((a+b)l+2w). In particular a fixed difference or a fixed sum reduces to a finite integer factorization, outside the zero differences described below.

Let R=(√b−√a)/(√b+√a). Since Δ≥2, comparing traces gives λ⁻¹≤R<1, with equality at the lower bound exactly when Δ=2. Also Lₙ=(λ^(n+1/2)−λ^(−n−1/2))/(√λ−1/√λ), so Lₙ²=1 precisely at n=0,−1. Likewise
```text
M/Δ = (λ^(i+j+1/2)/R−R λ^(−i−j−1/2))/(√λ−1/√λ).
```
Strict monotonicity of the hyperbolic sine shows M²=Δ² just when Δ=2 and i+j=−1 or −2. Here uᵢ=u₋₁₋ᵢ, since the two lifts of P on its real torus are z and R/z and R=λ⁻¹. These cases give the usual neighboring input.

## Unbounded regions with no additional square

For n≥0, λⁿ≤Lₙ<λⁿ/(1−1/λ) and L₋ₙ₋₁=−Lₙ. Also N≥2, hence λ≥2+√3 and (1−1/λ)⁻²<2.

* For i,j≥1 with j≤3i and i≤3j+2, H≥Lᵢ₊ⱼ≥λ^(i+j). The inequalities imply 2H>Lⱼ₋ᵢ². Unless j−i is 0 or −1, 1+cⱼuᵢ lies strictly between (H−1)² and H².
* For i=−I and j=−J−1 with I,J≥1, J≤3I−2 and I≤3J, one has a+b≥2N. Thus H≥2N S_I L_J−L_(I+J). This last expression is S_I L_(J−1)+S_(I−1)L_J≥λ^(I+J−2). Since I+J−2≥2 max(I−J−1,J−I), the same consecutive-square argument applies.
* For opposite signs of i and j+1/2 put n=|i|, m=|j+1/2| and v=|i+j+1/2|. If n≥3, m≥5/2 and n+m≥2v+13, only the zero case M²=Δ² can be square. To see this, let P(z)=L₊ z+l₋/z with L₊=(1+√(a/b))/2≥1/2 and l₋=R L₊≥1/(2λ). For any real exponent r with |r|≥5/2, P(λʳ)≥λ^(|r|−1)/2. Consequently u(λʳ)=(P(λʳ)²−1)/a≥λ^(2|r|−5), using a<λ and λ²>8. Direct substitution gives cⱼ=2(N+1)u(λ^(j+1/2)). Thus |G|≥Δ√(cⱼuᵢ)≥λ^(n+m−5). The formula for M bounds |M|<λ^(v+4), since Δ<λ², R≥λ⁻¹ and √λ−1/√λ>1. Now |Δ²−M²|<λ^(2v+8)≤|G|, excluding every nonzero gap to another integer square.

These inequalities also give an effective exhaustive algorithm for any fixed sum or fixed difference. For example, for d=j−i fixed, all |i|>3|d|+22 lie in one of the first two regions. For e=i+j fixed, all |i|>3|e|+22 lie in the third region. The remaining finite indices can be directly substituted. The zero cases are the already specified neighboring heights.

## Reproducible calculations

For every one of the 1,038 pairs a≤60, b≤1,000 and every −12≤i,j≤12, the original matrix and both integer identities agree in all 648,750 cases. They include 118,332 cases in the first region, 95,496 in the second and 49,824 in the third. With positive distinct original coefficients, and after excluding the ordinary indices and their Δ=2 reflections, none had an additional positive square at uᵢ.

On all 80,625 indexed nonpronic fixed-height models, every i from −1,024 to 1,024 other than zero was tested. Removing 4,292 ordinary neighbors left 165,115,708 positions. Only 23 passed the first 40 primes. None gave an additional solution. The range of x=g uᵢ can be many orders of magnitude larger than a direct small-height box.

A separate search tested the remaining congruence classes for the shifted roots on 20,995 models. For a primitive fixed coefficient D=A or B, an integral X=((S+δ)²−1)/D requires S+δ to be a square root of 1 modulo D. The Pell matrix gives S≡1 for even i, and S≡N for odd i. Factoring D and taking the full CRT product gives every residue class. Each nonzero shift class used its centered representative and each of the five translates by −2D,−D,0,D,2D. Both legs and i=floor(j/2)−1, floor(j/2), floor(j/2)+1 gave 26,700,375 positions. There were 115 initial survivors, 18 exact previously known or zero occurrences and no additional solutions. All root sets modulo 1 through 2,048 were independently checked by exhaustive residues.

The companion Lean source supplies five named integer lemmas for the two original factors, both gap factorizations and the consecutive-square obstruction. Its native compilation and axiom readback have a separate workflow receipt when available.
