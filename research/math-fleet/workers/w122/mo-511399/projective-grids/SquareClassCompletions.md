# At most two completions in each square class

Fix positive integers a,b, two distinct positive inputs m,n, and a squarefree positive integer f. At most two positive coefficients c of the form f C² make both (1+am)(1+bm)(1+cm) and (1+an)(1+bn)(1+cn) perfect squares. All coefficients and inputs may be arbitrarily large. Both completions can occur with distinct original coefficients.

Let s,t be the squarefree kernels of (1+am)(1+bm) and (1+an)(1+bn). Let D=fm and E=fn. The simultaneous conditions are equivalent to
```
s U² − D C² = 1
t V² − E C² = 1
```
with positive integers U,V,C. Here D and E differ. If s,t exceed one, Cipu and Mignotte give at most two positive solutions. If s=t=1, the same conclusion is Theorem 1.2 of Bennett, Cipu, Mignotte and Okazaki. [Cipu–Mignotte](https://doi.org/10.1016/j.jnt.2006.09.016) · [Bennett–Cipu–Mignotte–Okazaki](https://personal.math.ubc.ca/~bennett/BeCiMiOk.pdf)

It remains to prove the mixed case. Exchange the equations to arrange s>1 and t=1. A solution forces gcd(s,D)=1. As s is squarefree and exceeds one, sD cannot be a square. Put v=√s U+√D C. Then v>1, its inverse is √s U−√D C, and v² is a totally positive norm-one unit of the order ℤ[√(sD)]. Its totally positive norm-one units form a cyclic group. Indeed the least such unit ε>1 exists by discreteness of the integral trace, and division by its powers takes any positive unit into [1,ε). Write ε=P+Q√(sD), so P is integral.

Write v²=εʰ. The positive exponent h must be odd. Otherwise v itself belongs to the norm-one group and v+v⁻¹ is an integer, while v+v⁻¹=2√s U is irrational. Write θ=√ε. For odd h the quotient J_h=(θʰ−θ⁻ʰ)/(θ−θ⁻¹) is an odd integer. Indeed J_1=1, J_3=2P+1, and J_(h+2)=2P J_h−J_(h−2). As 2√D C=(θ−θ⁻¹)J_h, the ratio of any two eligible C is a ratio of odd integers. Thus all such C have the same 2-adic valuation.

If E is square, V²−E C²=1 has no positive C. Otherwise let N+W√E be the least nontrivial positive unit of norm one in ℤ[√E]. Every solution on the second equation arises from its kth power, with V its real coefficient and C=W L_k(N), where L_0=0, L_1=1, L_(j+2)=2N L_(j+1)−L_j. For odd k, L_k is odd. For k even, doubling gives v₂(L_k)=v₂(k)+v₂(N). In fact L_(2j)=2T_j(N)L_j, T_j is odd for even j, and for odd j the quotient T_j(N)/N is an odd integer by the odd Chebyshev recurrence. Consequently v₂(C) determines e=v₂(k) uniquely. For k=2ᵉh with h odd, the common integer H=T_(2ᵉ)(N)>1 divides V=T_h(H), again by odd Chebyshev divisibility. Substituting V=H V' leaves two equations with leading coefficients s and H² strictly greater than one. Their distinct C² coefficients are D and E, so the Cipu–Mignotte theorem gives at most two solutions. Positive C determines both positive square roots uniquely.

For an equality example take a=212520, b=2036161, m=1, n=59 and f=1. At c=1 the two positive square roots are 930298 and 300630900. At c=57121=239² the two positive square roots are 157220362 and 71249523300. In both triples a,b,c are distinct. Each product is verified using integer arithmetic in the companion Lean file.

In the Pell-power families of FreePellIndex.md the universally marked input is d. With a,b fixed, a second input x≠d therefore occurs in at most two fibers across every positive index simultaneously. If a repeated-coefficient fiber already has this input, at most one additional fiber can have it. In particular any three distinct fibers over the same fixed pair have precisely the seed in common. This includes every integral point on these fibers. It gives a restriction across models and leaves the six-input question on each individual model open.
