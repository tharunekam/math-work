# Four changed cross edges have at most three dyadic levels

Let the exceptional marked graph in the common-reflection theorem be K₂,₂ with signed-height coordinates (a_i,u_i) and (b_j,v_j). Its four squared distances use at most three dyadic levels. If both sides have unequal absolute heights, their maximum-to-minimum ratios are both 4. This removes the K₂,₂ exception in the fixed-level count: for each fixed L the entire family has R≥((L+3)/2)n−O_L(n^(2/3)). The examples in essential-terminal-four-level-sharpness.md attain the respective coefficients 2, 5/2, 3, 7/2 for L=1,2,3,4.

## An elementary four-point height inequality

Suppose (a_i,h_i),(b_j,k_j), i,j∈{1,2}, lie in the upper half-plane. The two sites on each side are distinct. Suppose ((a_i−b_j)²+h_i²+k_j²)/(2h_i k_j) is independent of i,j. If H=max(h₁,h₂)/min(h₁,h₂) and K=max(k₁,k₂)/min(k₁,k₂), then

    ((H−1)/(H+1))² + ((K−1)/(K+1))² < 1.

Use the symmetric form ⟨u,v⟩=u₀v₀−u₁v₁−u₂v₂ and the lift W(a,h)=((a²+h²+1)/(2h),a/h,(a²+h²−1)/(2h)). Direct expansion gives ⟨W,W⟩=1 and ⟨W(a,h),W(b,k)⟩=((a−b)²+h²+k²)/(2hk), greater than one for different points. Denote the lifted vectors by p_i,q_j. The half-differences U=(p₁−p₂)/2 and V=(q₁−q₂)/2 both have negative squared norm. They are orthogonal because all four cross inner products coincide. The two half-sums are both perpendicular to U,V, by equality of unit norms within each side and equality of the four cross products between sides. Their norm squares exceed one and their zeroth coordinates are positive. Thus both are positive multiples of one timelike unit vector T in the one-dimensional orthogonal complement. In an orthonormal basis T,E,G with the last two spacelike, write p₁,p₂=A T±B E and q₁,q₂=C T±D G, with A,B,C,D positive and A²−B²=C²−D²=1.

The linear functional ℓ(z)=z₀−z₂ gives ℓ(W(a,h))=1/h. Its representing vector (1,0,1) has norm square zero; in the orthonormal basis, ℓ(T)²=ℓ(E)²+ℓ(G)², with ℓ(T)>0. The absolute ratios of difference to sum of the reciprocal heights are (B/A)|ℓ(E)|/ℓ(T) and (D/C)|ℓ(G)|/ℓ(T). They equal (H−1)/(H+1) and (K−1)/(K+1). Both B/A and D/C are strictly below one and at least one of ℓ(E),ℓ(G) is nonzero. This proves the inequality.

## Application to the marked graph

Let λ>0, λ≠1 be the multiplicative change in the marked squared distances D_ij. Then 4u_i v_j=(λ−1)D_ij. Consequently the signed heights have one sign on each side, and their absolute values h_i=|u_i|, k_j=|v_j| give distinct folded sites within each side. The ratios H,K are powers of four since all D_ij belong to a single dyadic class. Moreover (a_i−b_j)²+h_i²+k_j²=D_ij+2u_i v_j is a fixed positive multiple of h_i k_j. If H,K both exceed one, both are at least four, and neither can be at least sixteen since 9/25+225/289>1. Thus H=K=4 and there are precisely three distinct products h_i k_j. If either ratio is one, there are at most two products.

For n≥79 there are two frozen axis anchors in this exceptional case. The opposite sides cannot share any absolute height, since the normalized tangential projection differences and the two squared heights give their marked squared distance in F in that event. The full proof of this projection inference is in essential-terminal-sharp-asymptotic.md. When L=3, both sides have two unequal heights and all four magnitudes are distinct. When L=2 at least one side has two distinct magnitudes and opposite sides are disjoint, giving at least three distinct magnitudes. When L=1 opposite sides already give two distinct magnitudes (and four equally marked pairs would contradict the earlier multiplicity bound). Thus in all cases one has at least L+1 distinct height rows, exactly as required for the fixed-L convex-grid proof. A finite enlargement of the constant covers the finitely many smaller n. This is a conventional proof, pending full kernel verification.

## A polynomial form for exact checking

Writing X for the difference of horizontal centres, p,q for their horizontal half-differences, u,v for the positive mean heights and h,k for the two half-height differences, let C>2 be the common value of ((a_i−b_j)²+h_i²+k_j²)/(h_i k_j). For both height differences nonzero put a=Cv−2u and b=Cu−2v. The four signed equations give 2Xp=a h, 2Xq=−b k, 2pq=−C h k and X²+p²+q²+u²+h²+v²+k²=Cuv. Their consequences are 2CX²=ab, a,b>0, 2b p²=Ca h² and 2a q²=Cb k². Eliminating X,p,q gives C v a h²+C u b k²=uvab. Consequently

    ab(u²v²−v²h²−u²k²)=2v³a h²+2u³b k²>0.

This proves the normalized height inequality with only real field operations. The four signed coefficient identities, final balance and strict-height identity were independently expanded as exact multivariate polynomials over the integers in checks/four-cross-heights-algebra.json; each difference has zero coefficients. The Lean construction is in incidence/FourCrossHeight.lean. Its kernel grade is tracked separately from the polynomial replay.
