# Unrestricted same-square-class replacements on all 95 source cubics

Across all eleven five-mark and 84 four-mark source cubics, select any coefficient c and any two of the stored positive inputs. The coefficient c itself is the unique positive coefficient in its square class that retains both selected inputs when the other two coefficients stay fixed. The statement is about all positive replacement sizes.

There are 330 choices on the five-mark sources and 1512 on the four-mark sources. The divisibility theorem in SquareClassIntersections.md first rules out incomparable square-related replacements. Direct integer arithmetic excludes every proper divisor c/h². Write a larger candidate as ch². For selected inputs x₁<x₂, set y=cx₁ and z=cx₂. Then h is a common Pell denominator at y and z. Write α=√(y+1)+√y, β=√(z+1)+√z, γ=√(z/y). The Pell reduction yields integers k,ℓ≥1 with
```
h = (α^k−α^(−k))/(2√y) = (β^ℓ−β^(−ℓ))/(2√z).
```
For y+1 nonsquare the permitted k are odd, and otherwise all k are permitted. The same rule holds at z. For h>1 one has k>ℓ: the denominator U_(k−1)(√(y+1)) strictly increases in its base for k>1 and increases in k. Also β^ℓ>α^k by the exact positive solution expression √(1+z h²)+h√z. Consequently
```
0 < Λ = γ α^k β^(−ℓ)−1
      = (1−β^(−2ℓ))/(1−α^(−2k))−1
      < 2α^(−2k).
```

For the initial bound take L=32(bitlength(z)+1) and C=10¹⁸ L³. All three numbers lie in a real field of degree at most 16. The first two are algebraic integer units with conjugates among ±α, ±α⁻¹ and ±β, ±β⁻¹ respectively. Their logarithmic heights are bounded by log α and log β. The height of γ is at most (log z)/2. Thus L dominates each of D h(γᵢ), |log γᵢ| and 0.16. The explicit real three-logarithm estimate of Matveev gives log|Λ|>−C(1+log k), since 1.4·30⁶·3^4.5·16²·(1+log 16)<10¹⁸. Comparing with the preceding inequality gives k<C(1+log k)+1. Since k−C(1+log k) increases for k>C and C²>C(1+2log C)+1, we have k<M=C². [Explicit Matveev bound, Ddamulira and Luca, Theorem 2](https://pure.mpg.de/pubman/item/item_3181483_1/component/file_3181485/Ddamulira-Luca_On%2Bthe%2Bx-coordinates%2Bof%2BPell%2Bequations_2020.pdf)

For τ=log α/log β and μ=log γ/log β the logarithm of 1+Λ gives 0<kτ−ℓ+μ<3 α^(−2k). For each nonsplit row the certificate supplies positive q, an integer p and a verified inequality
```
distance(q μ, ℤ) − M |qτ−p| > 1/1000.
```
It follows by the triangle inequality that 3q α^(−2k)>1/1000. Since α>2, any K with 4^K>3000q bounds k above. The continued-fraction computation only selects p,q. The displayed inequality and the final recurrence checks certify the result independently of how that pair was found.

When A=y(1+y) and B=z(1+z) have a common square class, write A=d p² and B=d q². For a candidate h put R²=A h²+(1+y) and S²=B h²+(1+z). Then (qR−pS)(qR+pS)=q²(1+y)−p²(1+z) is a nonzero integer. Its absolute value bounds h. The Pell denominator of index k is at least 2^(k−2), giving the smaller direct index cutoff.

The largest retained index bound is 103. Of the 1842 rows, 1830 use the logarithmic inequality and twelve use the split equation. The verifier recomputes the logarithmic bounds with independent decimal interval arithmetic and rebuilds the possible denominators using a separate recurrence. It also enumerates every proper square-quotient divisor of the original coefficient. In every row h=1 is the sole larger-or-equal multiplier and no proper divisor preserves both inputs. The producer uses outward-rounded integer bounds on 2·atanh after power-of-two range reduction. Its argument is at most 1/3, so the omitted series tail beyond 351 terms is less than one unit at its 1024-bit fixed precision. The independent verifier uses correctly rounded natural logarithms and square roots at 230 decimal digits, widened at every primitive operation.

Each receipt archive is gzip-compressed JSONL carried in base64. The source JSONL/JSON has fields abc and marks. Files contain individual witnesses for all 1842 choices. Full recertification uses square_replacement_bounds.py and verify_square_replacement.py. The latter can run standalone on an individual decompressed receipt archive.
