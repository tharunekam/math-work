# The whole translation circle embeds through twice the logarithmic norm scale

Write Γ=SL(2,Z), S,T for its original generators with both signs, and α=((3+√13)/2)^(1/4). At every n≥3, if W=[[a,b],[C,D]] reduces to T^k and C≠0, its original signed length L satisfies

    n² ≤ 20 α^(L+1)+2.

This holds also for its projective length. Consequently when 2d<n and 20 α^(d+1)+2<n² the actual signed ball intersects the whole ±translation subgroup precisely in {T^j: |j|≤d} and {-T^j: |j|+2≤d}. Reduction is one-to-one on the indicated integral matrices. Thus even a circular exponent depending on n and far from zero cannot enter before 2log_α n−O(1). For fixed integral signed A,B the analogous assertion for *all* A(±T^k)B follows by enlarging the cutoff by |A|+|B| and applying it to A^-1 W B^-1.

## Two integer word estimates

Write H=||W||₂. Use the positive unimodular core after possible signed row and column interchanges and central sign. Let K be the maximum run in its alternating R=[[1,1],[0,1]], L0=[[1,0],[1,1]] word. For a zero-entry matrix use its single parabolic run between the boundary orientations, and take K=0 for a signed rotation or identity. Every nonzero integral row v satisfies

    ||v|| ||vW|| ≥ B/(K+3) ≥ H/[2(K+3)],

where B is the largest absolute entry. Choose a primitive column containing B and apply integer orthogonal coordinate changes so that it is (A,B), 0≤A≤B. The regular continued fraction of A/B has all partial quotients ≤K+1. Indeed the columns are the images of 0 and ∞ by the R,L0 run action: R^k adds k, and L0^k adds k to the reciprocal. A terminal run may fix the starting endpoint, reciprocation removes or inserts a leading zero, and normalizing a terminal quotient 1 increases its predecessor by at most one. For v=(q,-p) with 0<|q|<B, choose consecutive convergent denominators q_i≤|q|<q_(i+1). Best approximation of the second kind gives |q A/B−p|≥|q_i A/B−p_i|=1/(q_i τ+q_(i−1))≥1/((K+3)|q|), since the remaining complete quotient τ≤K+2. For |q|≥B use ||vW||≥1; for q=0 use its product with the displayed column. Integer orthogonal transformations preserve these inequalities. This includes rational endpoint B=1.

For the second estimate, λ_k=(k+√(k²+4))/2 is the norm of either k-letter positive run, and λ_k≤α^(k+1). The scalar ratio asinh(k/2)/(k+1) is strictly maximal at the integer k=3 (the derivative numerator decreases strictly; compare 2,3,4). The exact positive-core marked length is sum_i(k_i+1)−1+l+e with orientation bits l,e, as in 46cec5ce588a4ae0f9731cfcc1bde2df5cd94449. Its value is a lower bound on the signed length. Consequently H≤α^(L+1)λ_K/α^(K+1), retaining the cost of a longest run. For single-run boundary matrices the same inequality uses projective length ≥K. Since α>4/3 and λ_K≤K+1,

    (2K+8)H ≤20 α^(L+1),    (K+3)H ≤10 α^(L+1).

For the first, (2K+8)(K+1)(3/4)^(K+1) peaks at K=5 and is <20, by successive-term comparison; the analogous maximum for the second factor is <10. Empty cores satisfy the bounds directly.

## The exceptional rational shear and its integrality

For any q>0,r with qk≡r mod n, put Δ=q(tr W−2)−rC. Then n² divides Δ, even for nonunit q: Δ=q(tr(WT^-k)−2)+(qk−r)C, and the trace of an integral principal determinant-one matrix is 2 modulo n². Now choose q=|C|/n and r=sgn(C)(tr W−2)/n. These are integers, satisfy qk≡r, and yield Δ=0 identically. The matrix U=W T^(-r/q) has determinant one and trace two. The integer matrix X=q(U-I)/n is nilpotent; entrywise integrality follows from W≡T^k and qk≡r mod n. If X=0 then W=T^(r/q), hence q divides r by integrality and W is an actual integral pure translation, with C=0. Here C≠0, so X is nonzero.

In a determinant-one integer basis P beginning with a primitive vector in its kernel, P^-1 X P=m E12 with m a nonzero integer. At the upper half-plane point i we have P^-1 W i=T^(nm/q) P^-1 T^(r/q)i. For any integral unimodular Q the two denominator moduli in the Möbius difference at i and i+r/q are at least one. Hence |Q T^(r/q)i−Qi|≤|r|/q and

    n ≤ q sup_Q |QWi−Qi|+|r|.

For the bottom row v of Q the exact displacement is √(||W||_F²−2)/(||v||||vW||). The previous row estimate and ||W||_F≤2B bound it by 2(K+3). Since q≤H/n and |r|≤(2H+2)/n, n²≤(2K+8)H+2, proving the claimed bound. The weaker sup bound L from projecting every signed step horizontally would already give n²≤(L+2)α^(L+1)+2. With C=0 integral determinant forces a=D=±1, and congruence to +T^k selects +1 for n≥3. The exact integral signed lengths are |T^j|=|j| and |-T^j|=|j|+2. This proves the complete ball intersection.

## Sharpness for actual exponents outside the integral rays

Let B0=T³ S T^-3 S^-1=[[10,3],[3,1]] and B0^j=[[a,c],[c,a−3c]]. Then a²−3ac−c²=1 and B0≡I mod 3. Put n_j=a+c and A_j=L0 B0^j. Its first column is (a,n_j); consequently A_j T A_j^-1 reduces to T^(a²) modulo n_j. Since c≡−a, we have 3a²≡1 and a²≡(2n_j+1)/3. Its least circular absolute exponent is (n_j−1)/3 and the explicit original signed word has length ≤16j+7. The expanding eigenvalue of B0 is α^8, so log_α(n_j)=8j+O(1). This proves the first genuine exponent outside the integral rays appears by 2log_α(n_j)+O(1) along an infinite family, matching the lower bound up to an additive constant. The levels begin 13,142,1549,16897,184318; n_j is even exactly when j≡2 modulo 3 by B0 mod 2. For a fixed unimodular A with primitive bottom row (p,q), the same construction with n_j=|pa+qc| and upper coordinate h of A(a,c) gives h²(q²+3pq−p²)≡1. If the fixed denominator has absolute value greater than one, the new circular exponent is again a positive linear distance from zero.
