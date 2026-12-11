# Oblique stress weights and adaptive chord residuals

2026-12-11 UTC; w57 generation 3; run w57-erdos99-20261205. Conditional written geometry; not the unrestricted root. Inputs: POINTED-TRACK-ACCELERATION.md, SIGNED-PURE-CUT-ACCELERATION.md, CHORD-LOCAL-RESIDUAL.md and their minimal original-coordinate full-cardinality P-core. This note strengthens the previous uniform 1/2 stress mass bound by using actual cut-specific, chord-specific positive weights. No new packing is substituted for the original target.

## 1. Exact oblique dual weights

Use the selected r pure cuts with pairwise disjoint unit-edge crossing sets from CHORD-LOCAL-RESIDUAL. Let u_j be the oriented unit contact, v_j=J u_j, s_ej the signed incidence of original diameter e, w_e its oriented vector of length D, and J_e the cuts it crosses. Write p_ej=s_ej (w_e/D) dot v_j and q_ej=s_ej (Jw_e/D) dot v_j=s_ej (w_e/D) dot u_j. Rows are zero outside J_e.

For each j choose an oblique covector n_j=u_j+tau_j v_j, subject to

    d_ej = s_ej w_e dot n_j = D(q_ej+tau_j p_ej)>0    (j in J_e).

Such n_j exist for actual exterior pure tracks satisfying the normal-cone and strict directional reachability hypotheses of POINTED-TRACK-ACCELERATION. Indeed the consistently oriented crossing diameter vectors lie in an angular interval [-beta_j,alpha_j] about u_j with alpha_j,beta_j>0 and alpha_j+beta_j<pi. The bisector m_j has m_j dot u_j=cos((alpha_j-beta_j)/2)>0. Take n_j=m_j/(m_j dot u_j). Then every d_ej is at least

    gamma_j = D cos((alpha_j+beta_j)/2)/cos((alpha_j-beta_j)/2)
            = D sin(alpha_j+beta_j)/(sin alpha_j+sin beta_j)>0.

The second expression follows from angle addition. In fact gamma_j is the maximum possible minimum d_ej among all oblique covectors: the convex combination of the extreme two chord vectors with weights proportional to sin beta_j and sin alpha_j equals gamma_j u_j. Its dot product with any n_j is gamma_j, so at least one extreme value is at most gamma_j. Bisector scaling achieves it, since every other vector lies between the extremes. This is a ray-entry value, not the length of the nearest vector in the entire convex hull; the old 1/2 bound follows because cos((alpha_j-beta_j)/2)<=1 and original diameter-vector separation gives D cos((alpha_j+beta_j)/2)>=1/2. Reversal of a cut changes u_j,v_j,n_j and all crossing incidence signs, leaving d_ej unchanged.

In the strict acceleration alternative, for retained nonzero amplitude cuts and neutral crossing diameters, the nonnegative obstruction weights obey

    mu_j u_j = sum_e lambda_e s_ej w_e.
    
Dotting with n_j gives the EXACT identity

    mu_j = sum_e lambda_e d_ej.

Thus there is no need to discard the transverse balance or lower-bound all mass by a universal constant. The obliqueness tau_j may be chosen independently for each cut, but it is shared by all diameters crossing that cut.

## 2. Weighted local residual and rank theorem

Let P be the matrix of longitudinal rows p_e. For arbitrary chosen positive oblique weights as above define

    R_e = min_c sum_{j in J_e} (q_ej-c p_ej)^2/d_ej.

Call a row good if R_e<1; impose q_e dot a=0 on the remaining rows. More generally let K be ANY linear subspace of amplitude space. For each e, put

    V_e = { (sqrt(d_ej) a_j)_{j in J_e} : a in K and p_e dot a=0 }.
    R_e(K) = | projection_{V_e} ((q_ej/sqrt(d_ej))_{j in J_e}) |^2.

Here V_e is an ordinary finite-dimensional linear image; zero image gives residual zero. For K=R^r the orthogonal-complement formula recovers R_e. If K decreases, V_e decreases and R_e(K) cannot increase. The projection formula makes the test exact on the chosen subspace, not just a sufficient bound on the full incidence row.

**Claim:** if R_e(K)<1 for every crossing diameter e, the only a in K with P a<=0 is zero. Consequently, with h=codim K,

    r <= k+h-1,

where k counts distinct original crossing diameter pairs, assuming the nonempty pure-cut family has at least one crossing diameter (as guaranteed by strict reachability).

Proof: retain just cuts with a_j nonzero and partition original P-core by their membership bits, as in CHORD-LOCAL-RESIDUAL. Neutral diameter e crossing a retained cut has velocity Delta_e with zero longitudinal component and transverse component q_e dot a. By the projection identity and Cauchy,

    |Delta_e|^2 <= R_e(K) sum_{j in J_e} d_ej a_j^2
                 < sum_{j in J_e} d_ej a_j^2.

The strict inequality uses positivity and a retained crossing cut. All unit contacts crossing distinct membership cells are on exactly one retained cut. Use the same independent second-order translations b_j and strict affine alternative as in CHORD-LOCAL-RESIDUAL. An infeasible acceleration system would have nonnegative mu_j,lambda_e not all zero and sum_j mu_j a_j^2 <= sum_e lambda_e |Delta_e|^2. Some lambda_e is positive by the equilibrium identities. The exact oblique identity gives

    sum_j mu_j a_j^2
      = sum_e lambda_e sum_{j in J_e} d_ej a_j^2
      > sum_e lambda_e |Delta_e|^2,

a contradiction. Thus strict accelerations exist; first-order negative diameter rows already shorten. Apply the original full-cardinality P-core component-slack reduction exactly as before to contradict minimality. No smaller-cardinality optimality assumption is introduced.

If dim K>0, at least dim K+1 nonzero longitudinal rows restricted to K are necessary to have the indicated cone equal zero: fewer rows give a kernel; exactly dim K either give a kernel or permit all row values -1. If dim K=0, k>=1 gives the claimed bound too.

A practical adaptive procedure begins with K=R^r. For any row with R_e(K)>=1, replace K by K intersect ker q_e. This lowers dimension by at most one; that row becomes good and all other residuals can only decrease. Repeat until all are good. It stops in at most k steps and yields the above bound with the ACTUAL codimension, not number of initially bad rows. It can avoid extra rows if an imposed transverse equation makes another bad row good without forcing it to vanish. One can also impose other linear equations, not necessarily chord rows. No claim that greedy choices minimize codimension.

## 3. Explicit weighted determinant and mixed-angle criteria

For P_e=sum p_ej^2/d_ej>0, Q_e=sum q_ej^2/d_ej, M_e=sum p_ej q_ej/d_ej,

    R_e=Q_e-M_e^2/P_e
       =[sum_{i<j in J_e} sin^2(theta_i-theta_j)/(d_ei d_ej)]/P_e.

When P_e=0 use R_e=Q_e. This follows by weighted square completion and the Lagrange identity. It is independent of independent cut reversals. In particular R_e<=sum q_ej^2/d_ej<=sum 1/d_ej. Taking the bisector-optimal covectors gives the easily verified sufficient condition

    sum_{j in J_e} 1/gamma_j < 1

for good residual, regardless of relative angles of the crossed tracks. If all such cuts have cone width at most omega<pi and every chord crosses fewer than D cos(omega/2) cuts, then all rows are good, and r<=k-1 with NO transverse equations. For omega=2pi/3 the sufficient bound is strictly fewer than D/2 crossings per chord, even for widely separated angular families. More generally, for each chord use the sum of reciprocals of its actual margins, not the total number of cuts. This gives a mixed-family criterion that the previous uniform half-mass bound cannot certify. At equality no strict conclusion is made.

As an algebraic example (not an optimizer or geometric realization), the two incidence rows p=(3/5,4/5), q=(4/5,-3/5) have unweighted residual 1, hence are bad for the old 1/2 test. With both positive weights d=2 the weighted residual is 1/2<1. This illustrates strict improvement of the scalar test, not existence of these incidence weights in an actual optimizer.

## 4. Scope

The result gives a sufficient obstruction to too many actual pure cuts; it does not prove bounds on their cone widths, crossed counts, or the original near-unit matching. Off-core cages remain open. The weighted scalar helper source is separate; acceptance requires native compiler, leanchecker and allowed-axiom audit. The present geometry is not independently reviewed or Lean-formalized. No root proof or upstream filing.
