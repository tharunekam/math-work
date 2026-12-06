# Two arithmetic rows and an unrestricted parabolic tube

Write s,t for the marked generators of Γ=PSL₂(ℤ) and Qₙ=SL₂(ℤ/n)/{±I}, and ±S,T,T⁻¹ for the original physical signed graph. For a primitive modular row v up to sign, let ρₙ(v) be its distance from (0,1) under the same three right matrix operations. This is a search on primitive rows, of quadratic state-space size. Let D and m be the true signed diameter and terminal count. Put α=((3+√13)/2)^(1/4).

For **every n≥4** suppose D≥2r+6 and n>α^(2r+3)+1. If each terminal matrix has **at least one of its two rows** of row distance ≤r, then g_{D−1}≥g_D. There is no limit on the number of short rows, the number of first-column classes, the terminal mass, the number of translation centers, or the arithmetic factors of n. This includes every r≤(1/(2log α)−ε)log n, about (1.67397−ε)log n, for large n. The cubic volume bound D≥(3/log 2)log n−O(1) supplies the diameter condition. Even n already has nonrise by parity.

A partial cover gives an effective lower bound too. Count physical covered terminal points a whose **bottom** row is short, and b whose **top** row is short. Write s₀ for the number of unpaired points in the entire terminal, and u for those with projective depth D−2. Under the two size inequalities the two groups are disjoint and all singletons occur in the first. The original closed bilateral neighborhood of the covered points has at least

    max(ceil(3a/2), ceil(7(a−s₀)/4)+u, b) + max(ceil(7b/4),a+s₀) + b

points. In particular 44|N|≥93(a+b)−61s₀+44u. For a purely paired terminal fully covered by the row condition, **44g_{D−1}≥49g_D**. The test can certify a complete physical comparison even when some terminal matrices have neither row short.

## Three separated families of long translation phases

Let P=⟨t⟩. A matrix x has bottom-row distance ≤r exactly if x=tᵏw with |w|≤r: choose the sign of the integral lift w to match x's bottom row and xw⁻¹ is an upper unipotent. Top-row distance ≤r similarly gives x=s tᵏw. Every implicated k has |k|ₙ≥D−3−r. Indeed the projection of a physical terminal has distance at least D−2, and the center differs from that projection by at most r. Include all k with |k|ₙ≥D−3−r, even those not used by the selected family.

Use the three integral representatives H=I,S,TS. The (r+1)-tubes around the three families Htᵏ with these long indices are **pairwise disjoint**. A meeting would give an integral W of length ≤2r+2 reducing projectively to T⁻ᵏ Hᵢ⁻¹Hⱼ Tˡ. For i≠j the cross matrix can be signed to have lower-left entry 1, and each diagonal entry then has magnitude at most one, by direct multiplication of the three matrices. The norm bound ||W||≤α^(2r+3)<n−1 forces its integral lower-left entry to be ±1. Normalize it to 1. An integral determinant-one matrix with this entry is exactly Tˣ S Tʸ. Its two diagonal entries x,y are congruent to the diagonal entries of the cross matrix minus k, plus l, respectively. Both have absolute value at least D−4−r. Its reduced free-product word has at least 2(|x|+|y|)−2 syllables, so its marked cost is ≥2D−2r−9>2r+2. This contradiction applies to all pairs of long indices, including those arbitrarily far apart along the phase circle.

## One-sided expansion of entire cyclic tubes

The closed right neighborhood of any selection in one such tube embeds, with its right moves, in the cyclic quotient ⟨Tⁿ⟩\Γ. If Tᵏv and Tˡw represent the same physical point with |v|,|w|≤r+1, the short word vw⁻¹ reduces to a translation. Its norm <n−1 forces its integral lower-left entry to vanish. It is an integral signed translation Tʲ, with j≡l−k mod n. This is precisely equality in the stated cyclic quotient, including wraparound. Left multiplying the entire description by H does not alter the argument.

Lift each point of a finite selected family in this cyclic quotient to Γ, and take its translates by T^{in}, −M≤i≤M. Each target of the right closed neighborhood has at most 2M+1+O(1) lifted occurrences, since a finite number of edges introduces fixed shifts in i. The arbitrary-set one-sided expansion 3/2 in Γ applies to all lifts. When the selected physical points belong to one projective sphere of radius at least two, every lifted point admits two descending right steps to a point at distance two from all the selected lifts. The previously proved 7/4 exposed-set bound applies to all of them. Divide by 2M+1 and let M grow to obtain the same two bounds on a whole tube. Signed arbitrary right expansion follows by adding the support and double-occupancy layers. This argument allows arbitrary numbers of nearby or overlapping right balls on each phase circle.

## Counting with the physical signs

In the I-family right expansion gives ≥3a/2. Its paired subset alone gives ≥7(a−s₀)/4. Each of the u singletons at depth D−2 is outside that paired right neighborhood because every paired point is at depth D. Left S maps the b points of the S-family into the I-family. In the S-family all b points are paired and give ≥7b/4 on the right. Left S and −S applied to the a points of the I-family fill both signs above every occupied projective location, contributing a+s₀ there. Finally a single actual left T sends the full S-family selection into the distinct TS-family, contributing b more. All three target regions are disjoint. This proves the displayed max bound. Using max(7b/4,a+s₀)≥(7/11)(7b/4)+(4/11)(a+s₀) gives its linear corollary.

If coverage is complete, odd levels have s₀=0,2 or 4. In the last case u=2: the four exponents are both signs of D−1 and D−2. For m≥25 the lower bound exceeds 2m−1 in every case, giving the required integer nonrise. For m≤24 use the already established all-level 24-point theorem. Thus the row criterion covers all physical terminal multiplicities.

## Verification on the original complete terminal sets

verify-cusp-tubes.py selects the *largest* r allowed by the two explicit inequalities and checks exact signed coordinates. Let λ=(3+√13)/2. For odd j the integer Vⱼ=λʲ+(−1/λ)ʲ satisfies Vⱼ<λʲ<Vⱼ+1. Hence (n−1)⁴>V_{2r+3} is exactly the required strict norm test. It uses V₀=2, V₁=3 and Vⱼ₊₂=3Vⱼ₊₁+Vⱼ. Starting at (0,1), the three row moves are (a,b)→(b,−a),(a,a+b),(a,b−a), identifying only global opposite signs.

Among 285 previously archived complete supports n≥4, 46 have full coverage and the partial neighborhood bound directly certifies 90 terminal comparisons. On the 187 odd levels these counts are 43 and 83. At n=813 the test uses 186 of 196 true terminal points, at n=361 it uses 136 of 156, and at n=1021 it uses 112 of 116. All three partial counts certify the full signed comparison. The replay checks its predicted lower neighborhood size against the two actual final ranks at every archived level. This local arithmetic criterion does not require a prime or an assumption that all terminal matrices are generic.
