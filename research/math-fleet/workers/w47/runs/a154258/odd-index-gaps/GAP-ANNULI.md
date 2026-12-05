# Exact counts of gaps exceeding 1 percent in every Fibonacci shell

Let S be the admissible positive shifts F_s+F_t² (s,t≥2, with at least one summand odd). For j≥0 let N_j be the number of consecutive pairs x<y in S with

    F_(6j) < x ≤ F_(6j+6)   and   100y > 101x.

Then N₀=6, N₁=31, N₂=46, and **N_j=45 for every j≥3**.

Consequently the total count of such gaps with x≤F_(6m) is exactly 45m−52 for m≥3. At an arbitrary cutoff X it is (45/(6 log φ))log X+O(1). These are exact frequencies for the integer Fibonacci shifts.

## Transfer from the quadratic model

Use the closed set E and the global Hausdorff estimate d_H(S,E/√5)=2 proved in GAP-SPECTRUM.md. One fundamental cell of E is [1,λ], where λ=φ⁶<18. The auxiliary scan at the wider cutoff 201/200 identifies exactly 54 model gaps there. For every such gap (u,v) its lower endpoint has distance greater than 1/400 from both cell boundaries, and |v−(101/100)u|>1/2000. The signed quadratic integer comparisons in the companion verifier prove those two strict estimates. Exactly 45 of the 54 ratios exceed 101/100.

Write t=λ^j/√5. Model intervals in the j-th cell occur at (t u,t v). Suppose t≥20000. Each model gap in the 45 produces a unique consecutive actual gap by taking the neighboring shifts around its midpoint. Both actual endpoints are within 2 of their respective model endpoints, since the model gap is longer than 8, both model endpoints are approximated by S, and the gap interior after removing 2 from either end contains no actual shift. Hence its left endpoint lies in [t,tλ) because t/400>2, and its discriminant y−(101/100)x is positive because t/2000>2(1+101/100).

Conversely take a consecutive actual pair in this cell with 100y>101x. Its interval has length larger than 200. The open interval obtained by trimming 2 from both ends contains no model point. Its midpoint therefore belongs to a unique complementary model interval (A,B), with |A−x|,|B−y|≤2 by the same Hausdorff argument in reverse. The slack gives B/A≥(y−2)/(x+2)>201/200 as x≥20000. A lies in this cell or an adjacent one because |A−x|≤2. A sufficiently large model gap in the previous adjacent cell has its left endpoint farther than t/(400λ)>2 from its upper boundary. A gap in the next cell has its left endpoint farther than tλ/400>2 from its lower boundary. This rules out both adjacent cells. On writing (A,B)=(tu,tv), the certified discriminant bound forces v/u>101/100. The two assignments are inverse because every interval in question has width greater than 8 while corresponding endpoints move at most 2. This proves exactly 45 actual gaps in each cell for t≥20000.

For j≥4, t≥φ²⁴/√5>F₂₄=46368. Since 0<φ^(−6j)/√5<1, Binet gives precisely the integer left endpoints F_(6j)<x≤F_(6j+6) in [t,tλ). For j=0 through 3 direct finite enumeration suffices. F₂₄+1=46369 is attained and bounds all the required right neighbors. F₂₅>46369 and F₁₃²>46369, giving the finite index bounds s≤24, t≤12. The replay lists the four exact initial counts. Summation yields 6+31+46+45(m−3)=45m−52.

Run `node gap-annuli.cjs` in this directory. The calculation uses only integer arithmetic, including every cutoff comparison. It concerns the spacing of the shifts and does not settle coverage by translated primes.
