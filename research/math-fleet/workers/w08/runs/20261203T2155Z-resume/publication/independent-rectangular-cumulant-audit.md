# Rectangular scalar cumulant audit

Conditional on the published matching recursion and its finite holding-path representation, the estimates in `analytic/rectangular-positive-cumulants.md` imply its two claimed all-order positivity regions. I found no missing case.

For a state (i,d) after d≥1 deaths, 1−b≥d(m−i)/[i(m−d)]≥1/(2k) if m≥2k. At R=1+1/(8k), this implies bR²<1 and 1−bR≥3(1−b)/4. Thus the larger disk contains no uncanceled holding pole. On |u|=R the quotient's squared modulus is (1+a²R²−2aR cosθ)/(1+b²R²−2bR cosθ). Its derivative in cosθ has sign −(a−b)(1−abR²), giving the claimed maximum at −R. This remains true for b=0. Terms with no preceding deaths cancel exactly.

For a given death at stage r, the charges from later stages have product ≤(k/r)^R≤2k/r. The extra post-death holding contributes ≤2rm/(qM) for the qth death, including the zero-population case q=r. Together these relaxations cost at most four times the original base per death. The remaining event probabilities and ordered-list overcount are the same as in the rectangular disk argument. With M=m−k≥m/2 the resulting X≤48k³/m.

In both stated regimes X≤48/1024. The logarithm given by its series about 1 has supremum ≤4X because |Q−1|≤2X<1/4. Consequently the absolute pth log-derivative coefficient is ≤4XpR^(−p)≤4X/[e log R]≤18kX. The baseline coefficient is ∑aᵢᵖ≥1, and is exactly k when n=k. Thus m≥1024k⁴ suffices in general and m≥1024k³ if n=k. The k=1 distribution gives positivity separately. The positive-radius Taylor coefficient identity yields exactly the sign of the physical scalar cumulant. These bounds do not prove the balanced all-size conjecture.
