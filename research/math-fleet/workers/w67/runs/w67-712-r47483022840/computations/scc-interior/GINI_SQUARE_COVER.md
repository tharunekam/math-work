# Pure square-cover cost from the absolute differences of outgoing degrees

Let C_B be the minimum cost of an all-ABB cover of all alternating squares of a finite weighted bipartite tournament, and let G_B=Σ_{i<j in B}p_i p_j |U_i−U_j| be the unnormalized Gini mean difference over unordered pairs. Write S_A=Σ_{a in A}p_a U_a(B−U_a). Then

    2 C_B=S_A−G_B.

Indeed at a B pair the two path-middle class weights x,y obey x−y=U_i−U_j. Its minimum pure cost is p_i p_j min(x,y). Summing x+y counts, at each A vertex, all B endpoint pairs it distinguishes. This proves the identity without minimizer or support-size assumptions.

## Rational degree-moment prices

Normalize the residual threshold to one, write r=(1−U)_+, e=(U−1)_+, and let Z,T,D,E be the sums of r,e,r²,e² on B with vertex weights. Suppose r≤R and e≤H throughout B. Take arbitrary real prices λ_r,λ_e and strictly positive η_r,η_e. Define

    J(λ,η,H) = [(1−λ)_+³−(−1−λ)_+³−(1−λ−2ηH)_+³+(−1−λ−2ηH)_+³]/(24η).

For B>0 the following computable bound uses no variances or moments of unknown mixed incidences:

    G_B ≤ B[λ_e T+λ_r Z+η_e E+η_r D]
              + B²[J(λ_e,η_e,H)+J(λ_r,η_r,R)].

Arrange the weighted B vertices in nondecreasing outgoing degree on the unit interval. Let q(s)=U−1 in that order. Two independent positions give G_B/B²=∫₀¹(2s−1)q(s)ds. This also follows by integrating the step function and pairing every two distinct intervals. Put t=2s−1. At each position the excess price remainder is bounded above by max_{0≤x≤H}[(t−λ_e)x−η_e x²], and the residual price remainder similarly uses −t,λ_r,η_r,R. Since e and r have disjoint support, the maximum of the two nonnegative profits suffices pointwise. Their sum gives the displayed simpler bound. If λ_e+λ_r≥0 they cannot both be positive at the same t, so replacing the maximum by their sum loses nothing.

For η>0 the bounded quadratic profit at input v is [v_+²−(v−2ηH)_+²]/(4η). Exact integration in t gives the formula for J. A chosen tuple of rational prices and rational degree bounds thus furnishes an upper bound on G_B using just rational operations. Equality in the one-price relaxation occurs at the clipped affine quantile min(H,max(0,v/(2η))). Using the separate degree moments improves on inserting a single unbounded standard-deviation estimate when the clipped tails matter.

## A lower Gini bound using the disjoint sign groups

For positive R,H let m_r and m_e be the masses where r>0 and e>0. Put q_e=T−E/H≥0 and q_r=Z−D/R≥0. Then

    G_B ≥ (B E−T²)/H + (B D−Z²)/R
           + B min(q_e,q_r)
           + (q_e−q_r)_+ Z²/D + (q_r−q_e)_+ T²/E.

A zero denominator contributes zero via the corresponding zero first moment. Indeed |U_i−U_j|=|e_i−e_j|+|r_i−r_j|. On pairs internal to the e-positive group use |e_i−e_j|≥(e_i−e_j)²/H. Its pairs with the complement contribute exactly (B−m_e)T. This gives the first variance term and (B−m_e)q_e. The r group gives the other variance and (B−m_r)q_r. Using m_e+m_r≤B, m_r≥Z²/D and m_e≥T²/E gives the claimed common bound. Swapping A,B gives both sides of the interval for C_A too.

## Transfer to genuinely mixed covers

Let M_a,M_b be the mass of actual AAB,ABB faces of any mixed cover, respectively. Let Q_a denote the sum over AAB faces of their products times their actual completion mass. Setting W_B=Σ_{i<j in B}p_i p_j gives

    (C_B−M_b)_+² ≤ W_B Q_a.

For each B pair retain its selected ABB middles. If the two remaining classes have weights x′,y′ then any remaining rectangle must be covered by AAB faces alone. The completion to a pure cover costs at most M_b+Σ p_i p_j min(x′,y′); the sum of p_i p_j x′y′ is at most Q_a. Weighted Cauchy proves the assertion.

At a normalized stationary model, using K=8, F_A=Σ_{b→a}p_b p_a r_b r_a, C_A^(3)=Σ_A p_a r_a³, J_A=Σ_A p_a e_a I_a, one has

    8 Q_a ≤ min(8B M_a, 8M_a+6J_A, 8(B−1)M_a+6F_A−3C_A^(3)).

Each selected AAB path has its sink in A and completion mass at most its sink's outgoing degree, at most 1+e_sink. All excess-weighted stationary marginals in A sum to 6J_A/8. Using instead the source's incoming mass, at most B−1+r_source, charges at most the residual-weighted marginals in A. The stationary equation 8M_v=6I_v−3r_v² supplies the third term. The F_A charge and its counterpart sum to Z_A Z_B. These inequalities may use any proved lower bound on C_B, including (S_A−upper(G_B))/2, or the independent sharp prefix bound in MISSING_TYPE_FLOORS.md. The parts may be interchanged.

Run `node verify_gini_square_cover.mjs`. Its integer comparisons test the pure cost identity, the direct conversion using actual AAB/ABB completion masses, the split-sign Gini lower estimate and four rational choices for the capped quantile prices. The calculation supplies structural inequalities at arbitrary support. It makes no further numerical mass-threshold claim.
