# Recentered fixed heights on arbitrary first coefficients

Fix A,h>0, B=4(Ah²+1), N=2Ah²+1, with 1+Bh²=z². Start a signed Pell ladder from a nonprincipal reduced simultaneous-square input X>0, so P²=1+AX, Q²=1+BX and X<h², choosing P,Q>0. Its normalized regular height is (NXⱼ+hPⱼQⱼ)/(Ah²). Since Xⱼ≡X mod h, integral regularity at any index implies h|X.

Write X=hk. Then Q²=4h²P²+4hk+1−4h². The positive odd d=2hP−Q satisfies d²≡1 mod 4h, and rationalization gives d<2h/P. Since P²≥1+h, d²<4h. Thus d=1, P=h−k, Q=2hP−1 and
```text
h²−(A+2)hk+k²=1.
```
All its positive solutions with 0<k<h consist of consecutive Lucas sequence terms h=Uᵣ, k=Uᵣ₋₁, where U₀=0, U₁=1 and Uᵣ₊₁=(A+2)Uᵣ−Uᵣ₋₁. The other root for h is (k²−1)/h, a nonnegative integer strictly less than k. Descent and reversal prove completeness. Conversely every such pair produces the stated two individual root identities. The still-required fourth-mark condition is z²=4Ah⁴+4h²+1.

At the preceding index P₋₁=P+hA, X₋₁=h((A+2)h−k), and X₋₁ X+h²=h⁴. Direct substitution gives W₋₁=−h², so C=A there. The condition on h at any regular index remains h|2(j+1): expand Pⱼ,Qⱼ modulo h² and use P≡−k, Q≡−1 and gcd(k,h)=1. For general A there may be additional conditions at primes dividing A.

For A=1 the Fibonacci example therefore applies for even h as well. The exact condition is j≡−1 modulo h/gcd(h,2). The first even case has h=8,n=5 and j=3. Its coefficients are (1,260,7572528955128868381), and its marks are 64, 7224942370114920, 480906613931044787928 and 29125111365880262. This use of a nonprincipal seed differs from the prescribed-height spectrum on the standard zero orbit.

## Bounds on non-Fibonacci parameters

* If A=s²>1, the putative square z² lies strictly between (2s h²)² and (2s h²+1)².
* If A+4=s² with s≥3, let Vᵣ=λʳ+λ⁻ʳ, λ+λ⁻¹=A+2, so Vᵣ²=4+A(A+4)h². Then (s z)²−(2hVᵣ)²=4Ah²+s². This is positive and less than 4hVᵣ+1, because s√A−A=4√A/(s+√A)>1 and h≥A+2. Consecutive squares exclude every index.
* For any fixed A>1 the quartic 4Ah⁴+4h²+1 has four distinct complex roots. Its smooth curve has genus one, so Siegel's theorem gives only finitely many integral h.
* For any fixed r≥2 there are only finitely many integral A too. Write H=Uᵣ(A+2), viewed as a polynomial in A, and f=4AH⁴+4H²+1. Its degree is odd. For r≥3 set A=2 cos θ−2, H=sin(rθ)/sin θ. At θ=π, f=−16r⁴+4r²+1<0. At the adjacent zeros θ=(r−1)π/r and (r−2)π/r, f=1. At their midpoint θ=(r−3/2)π/r one has A≤−2, H²≥1 and f<0. These three sign changes give three odd real roots and the odd pole at infinity gives a fourth branch point. Siegel applies to the resulting positive-genus hyperelliptic curve. For r=2, f=4A(A+2)⁴+4(A+2)²+1 is a squarefree quintic. The successive nonzero Euclidean remainders of f and its derivative mod 3, written in ascending coefficients, are [1,1,0,2],[1,1,2],[0,2],[1].

Across 499,501 odd nonsquare A plus the ancestral A=1 through 1,000,001 and 2≤r≤600, the 95-prime sieve left only the 599 Fibonacci controls among 299,201,698 evaluated pairs. Each survivor was checked as an exact integer square. Another 499 square A>1 were excluded by the elementary inequality above. The finite search does not eliminate the remaining unbounded two-variable region.


The further numerical checks on these new branches compare 31,100,160 half-index shifted-root positions on the 42,624 odd Fibonacci models and 15,503,360 on 21,248 even Fibonacci models. Both original roots and the nonprincipal roots were used. For the larger coefficient the tested residues include the signed products of its distinguished square roots of 1, using two translates on each side. The smaller coefficient uses the stated integer shifts through 12, together with signed n, h, h+n, h−n and 2h. All final survivors were zero or previously marked inputs. The even models also underwent 43,536,868 nontrivial unshifted positions, with 284 known neighbors removed, and a separate scan of every x≤65,536 on 4,224 models, totaling 276,824,064 positions. No additional positive input was found. Run `node lucas-seed-census.mjs` to reproduce both arithmetic progressions, the finite ranges, every survivor and the complete compressed seed counts.
