# Clique hierarchy from one-sided vacancy covariance

Status: written mathematics and independently executed exact rational replay; no new Lean certificate and no proof of CofinalSparseWitnesses.

Use the vacancy-biased face law and notation of odd_return_debt.md. In each positive-vacancy m-face, mu_ij=q_ij/[m(m-1)v_F], mu_i=sum_j mu_ij, W_ij=mu_ij/(mu_i mu_j) on the active directions, and e_F=4d_F/(lambda v_F). The accepted MarkedReplacement module supplies the canonical marked-selector algebra, while MarginalVacancyDebt remains a pending candidate. In geometric normalization the written one-sided inequality says, for 0<=g<=1,

    E_pair g(i)g(j) >= (E_mu g)^2 - e_F,   E_v e_F <= theta.       (1)

The present argument strengthens the previous odd-return test to a hierarchy of all complete graphs in the pair-support graph. Large chromatic number alone does not force these cliques.

## 1. Support clique recurrence, allowing likelihood-ratio tails

Let H_ij=1_{q_ij>0}, a symmetric zero-diagonal adjacency matrix. For a set T of active directions define t_s(T) as the sum, over ordered s-tuples in T, of the product of their mu weights and all H edges between their entries. Set t_0=1. These are ordinary homomorphism densities with a restricted (possibly subprobability) vertex measure. Because H has zero diagonal, positive summands are genuine distinct cliques. Write t_s=t_s(all active directions). For K>=1 let a_K=E_{mu x mu}(W-K)_+.

For any S subset T, (1) with g=1_S and pointwise W<=K H+(W-K)_+ give

    K sum_{i,j in S} mu_i mu_j H_ij >= mu(S)^2-e_F-a_K.           (2)

If W<=K on T x T, the a_K term may be replaced by zero. For s>=1, sample an ordered (s-1)-clique in T with its unnormalized product measure of total mass t_{s-1}. Let S be its common neighborhood within T. Integrating mu(S) gives t_s and integrating the left side of (2) gives K t_{s+1}; the requirement of a mutual edge between the last two vertices is precisely H. Weighted Cauchy-Schwarz now gives, whenever t_{s-1}>0,

    K t_{s+1} >= t_s^2/t_{s-1} - (e_F+a_K)t_{s-1}.               (3)

When t_{s-1}=0 all later counts vanish. In particular t_{s-1}<=1 gives the weaker bound K t_{s+1} >= t_s^2-e_F-a_K, valid also in the zero case. Vacancy-biased averaging and Jensen, with c_s=E_v t_s, yield

    K c_{s+1} >= c_s^2-theta-E_v a_K.                            (4)

For every fixed r, suppose along a sequence theta->0 and the likelihood ratios are asymptotically uniformly integrable in vacancy-biased expectation, meaning lim_{K->infty} limsup E_v a_K=0. Start with c_1=1. If liminf c_s>=b>0, choose one fixed K so limsup E_v a_K < b^2/4. Equation (4) implies liminf c_{s+1}>= b^2/(2K)>0. Induction proves liminf c_r>0 for every fixed r. Thresholds may be different at every step; a single threshold tending to infinity would not justify this conclusion without a quantitative tail rate.

In particular bounded vacancy-biased directional mutual information suffices, by the previously proved a_K log K <= I_F+1/e (Euler's number in this entropy bound). A sequence with any fixed K_r excluded throughout its positive-vacancy faces, or with E_v t_r->0, must therefore have E_v I_F->infty: otherwise pass to a bounded-information subsequence and apply the induction. This extends the information obstruction beyond triangles to arbitrary fixed clique sizes. Quantitatively, if E_v I_F<=M, set b_1=1 and recursively choose K_s=exp(4(M+1)/b_s^2), b_{s+1}=b_s^2/(2K_s). For theta<= min_{1<=s<r} b_s^2/4, (4) gives c_r>=b_r. This is a weak but explicit finite bound, not a universal upper bound on mutual information.

## 2. A geometric obstruction without assuming tail control

For an actual face, put vbar_F=(m-1)v_F/m and h_i=m mu_i. For b in (0,1) let T={i:h_i>=b}; its mu mass is at least 1-b because the excluded mass is at most b. Since q_ij<=1,

    W_ij=q_ij/(vbar_F h_i h_j) <= K=1/(vbar_F b^2)   on T x T.

Use (3) with zero tail. For t_s(T)>0 put R_s=t_s/t_{s-1}; then K R_{s+1}>= R_s-e_F/R_s. Rearranging the quadratic gives R_s<=K R_{s+1}+sqrt(e_F). If there is no K_r in H, take the first zero t_j with j<=r; it satisfies j>=2 and R_j=0. Working backwards to R_1=t_1(T)>=1-b proves

    e_F >= (1-b)^2 / (1+K+...+K^(r-2))^2.                      (5)

This includes the case where the restricted T loses its last edge earlier. With b=1/2 and K=4/vbar_F>=4, the geometric sum is at most (4/3) K^(r-2), giving

    e_F >= (9/64) (vbar_F/4)^(2(r-2))  on K_r-free faces.       (6)

Thus if every positive-vacancy face has K_r-free support,

    theta >= (9/64) (vbar/4)^(2(r-2)), vbar=(m-1)v/m.           (7)

Indeed E_v vbar_F >= vbar by E v_F^2>=v^2, and Jensen applies to the positive integer exponent. The sharper earlier triangle-free bound theta>=vbar^2 should still be used for r=3. More generally (6) bounds E_v [1_{K_r-free} vbar_F^(2(r-2))]; using relative face concentration from face_ratio_stationarity.md, the vacancy-biased probability of K_r-free faces tends to zero if theta=o(v^(2(r-2))) and theta->0. To justify this last step, v_F>=v/2 outside a set of vacancy-biased probability at most E|v_F/v-1|, which tends to zero.

## 3. Weighted cliques for bounded likelihood ratios

Define u_s as the analogous clique count with W in place of H (again u_0=1); then u_1=u_2=1 by normalization. If W<=K everywhere, for each fixed ordered (s-1)-clique put g(j)=product of its W edges to j, divided by K^(s-1). This is in [0,1]. Apply (1), multiply by K^(2(s-1)), and integrate over the (s-1)-tuple with its product of mu weights and W clique factors. The same weighted Cauchy-Schwarz gives

    u_{s+1} >= u_s^2/u_{s-1} - e_F K^(2(s-1)) u_{s-1}.          (8)

This concerns the normalized weighted counts, not the support counts and not actual coincident geometric vacancies. For fixed K,r, all u_s are bounded by K^(s(s-1)/2). Starting with u_1=u_2=1, the ratio recurrence from (8) gives liminf u_r>=1 whenever e_F->0: inductively if u_s/u_{s-1}>=1-o(1), then u_{s+1}/u_s>=u_s/u_{s-1}-e_F K^(2(s-1))/(u_s/u_{s-1})>=1-o(1). Under a common fixed K and theta->0 the result holds in vacancy-biased probability and liminf E_v u_r>=1, by Markov on e_F and nonnegativity. It is not asserted for unbounded W merely from uniform integrability.

## 4. Scope and replay

The exact replay checks (1) on indicators, (3) with clipping and on high-marginal restrictions, (5) in clique-free tables, and (8) with the actual maximum likelihood ratio. It uses reduced BigInt rational arithmetic, ordered clique sums computed by an independent increasing-index enumeration, exhaustive ternary four-axis tables, complete/bipartite/block controls and deterministic larger tables. For synthetic tables the price debt is the maximum negative signed quadratic over all signs, which bounds centered marks by multi-affinity (zero diagonal). For actual graphs the debt is computed by literally constructing every row replacement, checking square exclusion and exact price. It covers the complete Q3 square-free census, greedy Q4/Q5 inputs, and the existing Q5 55-edge/one-vacancy witness. Entropic and asymptotic conclusions are analytic, not a new kernel certificate. No clique here is asserted to be a set of vacancies rooted at one vertex. Diffuse complete tables satisfy the constraints; the missing geometric control and unrestricted CofinalSparseWitnesses remain open.
