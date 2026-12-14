# G26: simultaneous partition transport and centered cyclic compatibility

Continuation of triangle-moment-transport.md, interval-far-transport.md and W103's original rounded-cut attribution. This is a necessary-condition result, not an unrestricted Ramsey proof.

## 1. Finite graph identities and three-label projection

Let A be the original symmetric adjacency, B=A∘L the triangle-free original edges, C=A-B the triangle-covered original edges, g=A1, b=B1. Let q_i (i=0,1,2) be three fractional label vectors in [0,1] with q_0+q_1+q_2=1 pointwise. Put
    x_i=B(1-q_i), y_i=Cq_i, H_i=x_i+y_i, r_i=x_i-y_i=b-Aq_i,
    W_i=x_i^T y_i, S_i=sum_v H_i(v).
In this note sums are unnormalized unless marked E. The previous interval endpoints are l_vi=|r_i(v)|, u_vi=g_v-|b_v+(Aq_i)_v-g_v|, with H in these intervals. Crucially the three vectors are not independent:
    sum_i H_i(v) = g_v+b_v.                                        (1)
Also 4 sum_i W_i=sum_{v,i}(H_i(v)^2-r_i(v)^2).

Use any previous individual interval or triangle-moment dual centers Z_vi=z_i+gamma_i q_i(v), gamma_i>=0. If R_i is the previous unnormalized triangle lower moment sum_v q_i(v)H_i(v)>=R_i, then sum_v Z_vi H_i(v)>=z_i S_i+gamma_i R_i. Let P_vi=clamp(Z_vi,l_vi,u_vi). Define the old unclipped individual lower bound
    D_i=2 z_i S_i+2 gamma_i R_i-sum_v Z_vi^2
           +sum_v (P_vi-Z_vi)^2-sum_v r_i(v)^2.
The previous theorem gives 4W_i>=max(0,D_i).

Projection onto an interval satisfies (P-Z)(H-P)>=0. Therefore
    sum_i(H_i-Z_i)^2 >= sum_i(P_i-Z_i)^2
                 +(g_v+b_v-sum_i P_i)^2/3.
The last term follows by Cauchy and (1), and is strictly positive whenever the independent projected coordinates fail row compatibility. Averaging the three previous far-slot upper bounds now allows this additional debit.

There is an exact stronger row projection. For each v choose a common shift s_v with
    Q_vi=clamp(Z_vi+s_v,l_vi,u_vi),   sum_i Q_vi=g_v+b_v.
Existence follows from interval feasibility (the actual row H is feasible), continuity and monotonicity. The shift may not be unique but the projected coordinates are unique, since the squared Euclidean distance is strictly convex. For any H with the same row sum and intervals,
    sum_i (H_i-Z_i)^2 >= sum_i(Q_i-Z_i)^2+sum_i(H_i-Q_i)^2.         (2)
Indeed expand the squared distance and use the projection inequality with Z_i+s_v; the extra s_v terms cancel by (1). Define G_row=sum_{v,i}[(Q_vi-Z_vi)^2-(P_vi-Z_vi)^2]. Then G_row>=sum_v(g_v+b_v-sum_i P_vi)^2/3. This is exact within the row box-plus-sum relaxation, not graph realizability.

## 2. Centered column and cyclic compatibility

For fractional partitions put M_{vi}=q_{i-1}(v)-q_{i+1}(v), cyclic indices mod 3. Thus sum_i M_vi=0. Because A,C are symmetric,
    sum_{v,i} M_vi H_i(v)=0.                                      (3)
Indeed the b term in H_i=b-Aq_i+2Cq_i cancels rowwise; the remaining cyclic antisymmetric sums cancel pairwise by symmetry. This does not assume regularity or triangle moment optimality.

Let e_i=S_i-sum_v Q_vi be the column total residual; sum_i e_i=0 by (1). Set E_vi=H_i(v)-Q_vi, and E0_vi=E_vi-e_i/N. Then E0 has zero row and column sums. The exact orthogonal decomposition gives
    sum E^2 = sum_i e_i^2/N + sum E0^2.
Define M0_vi=M_vi-(sum_v M_vi)/N, V=sum M0^2, and
    Delta=-sum_{v,i} M_vi(Q_vi+e_i/N).
By (3), sum M0 E0=Delta. Cauchy therefore gives
    sum E^2 >= sum_i e_i^2/N + Delta^2/V,
with quotient omitted at V=0 (then Delta=0). The formula is sharp within the affine residual relaxation: E0=(Delta/V)M0 has zero row/column sums and satisfies the required contrast, although it may violate original interval constraints. For a binary partition with class sizes n_i,
    V=2N-[(n_0-n_1)^2+(n_1-n_2)^2+(n_2-n_0)^2]/N
     =6(n_0 n_1+n_1 n_2+n_2 n_0)/N.
The nonnegative residual debit is valid for all three-label partitions, including arbitrary fractional partitions.

Combining (2),(3), and the previous dual moments yields the new finite theorem:
    4 sum_i W_i >= max(sum_i max(0,D_i),
               sum_i D_i + G_row + sum_i e_i^2/N + Delta^2/V).      (4)
This strengthens exact row projection, not merely the previous individual variance bound. It retains the column sums and symmetric original-edge incidence across all labels. All graph extractions here are mathematical proofs; scalar and finite-sum supporting theorems are in PartitionTransport.lean and PartitionCyclic.lean.

For the inherited far-slot ledger T<=R+2 c_slot^T q_i-2W_i, with T=sum_v[(L^3)_vv+2h_v] and the prior definitions of R,c_slot, average over i and use sum q_i=1:
    T <= R+(2/3) sum_v c_slot,v -(1/6) RHS(4).
Here RHS(4) means the max lower bound on 4 sum W_i. One can take the minimum with all prior single-label caps and other previously established inequalities.

## 3. Fixed-offset limit

At N=(d+j)^2+floor((d+j)/2)+eta for fixed j, bounded degree surplus and the centered adjacency estimate imply A/d acts as the mean projection in normalized L2 on bounded vectors. Use t=b/d clipped to [0,1], tau=E t, lambda_i=E q_i, m_i=E(t q_i), S_i/dN -> tau+lambda_i-2m_i. The normalized intervals become [|t-lambda_i|,1-|t+lambda_i-1|], the normalized row sum becomes 1+t, and the previous normalized triangle moment lower bounds apply to each label. Let D_i, G_row, e_i, Delta and V denote the corresponding limiting quantities with all norms and products averaged and coordinates divided by d (thus e_i is now the mean column residual). The centered contrast M has bounded entries independent of d. Then
    kappa <= H0+E(a-t)^2+(2/3)(a-tau)
       -(1/6) max(sum_i (D_i)_+, sum_i D_i+G_row+sum_i e_i^2+Delta^2/V)
where beta=2j+3/2, alpha=lim E(g-d), K=floor(beta-alpha), a=beta-alpha-K, H0=K-alpha. Omit the quotient if V=0. This follows by dividing the finite ledger by Nd² and taking limits along subsequences. For fixed bounded centers, the row projection is continuous on feasible bounded interval/row-sum data: choose shifts within the bounded interval of endpoint-minus-center values, and any convergent sublimit must give the unique projected coordinates. Hence the mixing approximation and convergence of the joint empirical law of (t,q_0,q_1,q_2) justify all bounded row and column expressions. For V>0 the quotient is continuous; V=0 can simply omit it. This is a necessary condition, not universal nonexistence.

## 4. Exact actual graph strict controls

Independent exact Python audit (all rationals, integer graph ledgers): 152 actual C4-free graphs, 112 irregular, 26160 three-class partitions, 194737 vertex row checks, 78480 far-slot cap checks. 4159 positive Cauchy row debits, 4113 strict exact row-vs-Cauchy projections, 12477 strict mean-cap improvements, 3 strict improvements over the best of the same three individually optimized labels. The cyclic audit uses the same graph/partition collection (not independent additional graphs): 3721 positive column debits, 3888 positive cyclic debits, 11814 strict centered cap improvements and 21 caps stronger than the best of the same three labels. Two executions each byte-identical. Local attached audit bytes, not claimed remotely archived.
- Atlas 436, N=7,d=1, partition (0,0,1,2,1,2,1), K=2: best of three 64, mean 577/9; Cauchy 1724/27, row projection 6881/108, centered 192557/3024, actual T=40. Exact row debit 43/18 vs Cauchy 14/9.
- Atlas 94, N=6,d=1, partition (0,1,2,0,1,2), K=0: the three individual optimized caps and row projection all equal 145/4; row and column debits zero; Delta=3,V=12, cyclic debit 3/4, new cap 289/8, actual T=6. Thus symmetry alone adds a genuine debit not captured by the optimal row relaxation.
- Regular expanded Petersen (one vertex expanded to triangle), N=12,d=3, partition cyclic labels 0,1,2 repeated, K=0: mean cap 607/4, row cap 21847/144, centered cap 262115/1728, actual T=66. This is a strict improvement of the simultaneous mean cap, not of the best individual label (150).
- Actual nearest-band atlas 127, N=6,d=2, partition (0,0,0,1,2,0), K=0: mean 19/3, row cap 37/6, centered cap 1325/216, actual T=0.

Source SHA256 row audit 76c930d22e9b51fac431fe81c6550c73e881fba4c542d5a400206395595edf1b; JSON 1ecf2005d14f6e5f30d75b50277086c2c69f1030979cec75f491f3a508a0cf9e. Centered audit source 006197cbe73b227bf0dfbc1c26e07cd9f0e7b92275d7dff3c80a1377f3e216a8; JSON c4273ef8eabe9f8cb692bcd10e97f739950761f8e8e446109ac47680671c375a. Both require triangle_moment_transport_audit.py and the far-neighborhood graph generator helper. Initial row audit caught a Python integer-to-float division; converted all lower bounds to Fraction and reran exact. None of the small actual graphs is a large-order Ramsey witness. No claim of superiority over every previously optimized label is made.

## 5. Formal scope

PartitionTransport.lean: six scalar/finite-sum declarations, including projection, row Cauchy, exact shifted projection and rational separation. First run 49312650921 failed only because dsimp made no progress on a reduced congrArg equality. Removed redundant tactic without changing signatures. Successful strict run 49313235848.
PartitionCyclic.lean: five scalar/finite-sum declarations (cyclic cancellation, centered quadratic dual and quotient, binary contrast norm, rational separation), successful first strict run 49313738457.
No root proof, no canonical filing. Graph extraction, feasibility of clamp shifts, full affine optimality and limit arguments are mathematical rather than end-to-end Lean formalizations.
