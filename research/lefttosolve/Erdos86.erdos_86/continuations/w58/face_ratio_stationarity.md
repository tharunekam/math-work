# Relative stationarity on random coordinate faces

Status: new written argument and independent exact rational replay. The canonical marked-selector Lean source is a separate candidate, not yet a kernel certificate. Neither result proves CofinalSparseWitnesses.

## Finite face-family theorem

For a square-free graph G in Q_n let delta=p(G)-1/2>0, v>0 be its ordinary geometric empty-square fraction, lambda=delta/v, and R=delta^2/(4v). Choose a uniformly random m-dimensional coordinate face F, 2<=m<=n. Write delta_F,v_F for its own normalized statistics, so E delta_F=delta and E v_F=v. In each face use the fixed parity-row replacement on its own m directions. Let B be any common upper bound for excess minus lambda times vacancy of every deterministic row replacement of every such face. For example, B=P_m(lambda)-1/2, where P_m is the exact finite global maximum of density minus lambda times geometric vacancy. It is sufficient to take the maximum over this particular face family and its replacements.

Set A_F=delta_F/2-lambda*v_F/4, d_F=B-A_F, D=B-delta/4, and theta=4D/delta. The half-retention replacement identity proves d_F>=0 and E d_F=D, so D>=0. Notice theta=(lambda*B-R)/R, with no dependence on an absolute lower bound for v.

For the m rows within F write delta_Fi=p_Fi-1/2, q_Fij for the fraction of empty ij-squares (q_Fii=0), r_Fi=(sum_j q_Fij)/(m-1), and g_Fi=delta_Fi-lambda*r_Fi. Then mean_i r_Fi=v_F. Given any marks b_Fi in [-1,1], which may be chosen independently for every face using the entire restricted graph, define

    L_F(b)=mean_i b_Fi*g_Fi,
    Q_F(b)=sum_ij q_Fij*b_Fi*b_Fj/(m*(m-1)).

Independently retaining the rows of F with probabilities 1/2 +/- a*b_Fi, for 0<a<=1/2, gives exact expected excess minus vacancy-price A_F +/- a L_F(b)-lambda*a^2 Q_F(b). Every deterministic outcome is allowed by the cap B. Hence

    a*|L_F(b)| <= d_F + lambda*a^2 Q_F(b).                    (1)

In particular with b_Fi=sign(g_Fi), Q_F(b)<=v_F, and averaging over the faces gives, for M=E mean_i |g_Fi|,

    M <= D/a + delta*a.                                       (2)

If theta<=1, choose a=(1/2)*sqrt(theta) when theta>0, and let a decrease to zero otherwise. Then M/delta<=sqrt(theta). This is scale-relative local row-marginal alignment even though the mark can use all the fixed bits of the face.

The two individual face statistics concentrate as well. Because A_F<=B and E A_F=delta/4,

    E|A_F-delta/4| <= 2D.

Put U_F=delta_F-lambda*v_F. It is the mean of the g_Fi, so E|U_F|<=M. Since 4A_F=delta_F+U_F, the identities delta_F-delta=4(A_F-delta/4)-U_F and lambda*(v_F-v)=4(A_F-delta/4)-2U_F give

    E|delta_F-delta| <= 8D+M,
    lambda*E|v_F-v| <= 8D+2M.

Consequently, if theta<=1,

    E|delta_F/delta-1| <= 2theta+sqrt(theta),                 (3)
    E|v_F/v-1| <= 2theta+2sqrt(theta).                         (4)

This uses optimization over row retentions separately inside each face, not merely unbiased sampling or concentration in absolute density units.

## Face-dependent normalized covariance

On a face with v_F>0 write mu_F(i,j)=q_Fij/(m*(m-1)*v_F) and mu_Fi=r_Fi/(m*v_F). For any face-dependent bounded mark b set c_F=E_mu_Fi b_Fi. When v_F=0 set c_F=0; both terms in the following quadratic comparison then vanish. Since |c_F|<=1, h_Fi=(b_Fi-c_F)/2 is an allowed mark. Symmetry gives

    4Q_F(h)=Q_F(b)-v_F*c_F^2.

Apply (1) to h at a=1/2 and discard the nonnegative left-hand side. Pointwise,

    (v_F*c_F^2-Q_F(b))_+ <= 16d_F/lambda.

Thus uniformly over every family of bounded marks, including a face-dependent choice maximizing the negative residual,

    E[(v_F*c_F^2-Q_F(b))_+]/v <= 4theta.                     (5)

On faces with v_F>0 the quantity inside the expectation divided by v_F is the negative part of the normalized covariance. In particular it converges to zero in probability if theta tends to zero: by (4) the exceptional faces with v_F<v/2 have vanishing probability, and on the others Markov's inequality applies with the factor 2. The same reasoning allows marks depending arbitrarily on the face. For local row alignment with the normalized marginal, define mu_Fi=0 when v_F=0. Then the triangle inequality gives

    E sum_i |delta_Fi/(m*delta)-mu_Fi|
       <= M/delta + E|v_F/v-1|,

where the second term also bounds the zero-vacancy cases. For theta<=1 the right side is at most 2theta+3sqrt(theta).

## A necessary dimension window from integer vacancy

Let S_m=binom(m,2)*2^(m-2) be the number of geometric squares in a face. A positive vacancy count has v_F>=1/S_m, so Pr(v_F=0)>=1-S_m*v. Nonnegativity and unbiasedness also give E|v_F/v-1|>=2 Pr(v_F=0). Combining with (4), for theta<=1,

    S_m*v >= 1-theta-sqrt(theta).                            (6)

This supplies a finite lower bound on the common price gap whenever the expected number of empty squares in the face is below one. Equivalently, if S_m*v<1 then theta>=((sqrt(1+4*(1-S_m*v))-1)/2)^2; the inequality is automatic when theta>1.

In a hypothetical superhalf limit, use the ratio-optimal diagonal sequence from vacancy_ratio_stationarity.md, with R tending to C>0. Uniform row contraction permits taking v tending to zero, lambda tending to infinity, and the ambient dimensions as large as needed for each price. For any growing face dimensions m for which lambda*(P_m(lambda)-1/2)-R=o(R), theta tends to zero. Equations (3)-(5) are then relative concentration and local stationarity at every such dimension, even when the absolute surplus and vacancy vanish. Equation (6), using lambda^2*v=4R, requires S_m >= (1-o(1))*lambda^2/(4C). Thus a face scale below this integer-vacancy window cannot approximate the limiting optimum with relative error o(1). No estimate is known that places the actual P_m in the needed window; the conclusion is a necessary condition, not a proof of a positive C or its impossibility.

## Canonical Lean and independent replay

MarkedReplacement.lean adds arbitrary coordinate-selector rounding directly to the canonical SimpleGraph graph/edge/vacancy polynomials and the symmetric half-retention second-difference inequality. It uses the canonical rooted normalization (including the zero diagonal), so its covariance polynomial equals the geometric one multiplied by (m-1)/m. Rescale the price accordingly when comparing the two statements. The source must pass the pinned checker before any Lean acceptance is claimed.

The companion face_ratio_stationarity_replay.js constructs actual labelled cube graphs, enumerates every retained-direction subset on every sampled face, and computes all prices and bounds with reduced BigInt rational arithmetic. It examines the complete square-free Q3 census, deterministic greedy Q4/Q5 samples and the existing 55-edge, one-vacancy Q5 witness. The resulting 92 eligible graphs give 288 complete face families, 5,940 restrictions, 36,352 literal row-replacement graphs, 108,344 marked price comparisons, 1,728 finite averaged bounds and 268 integer-vacancy checks. None of these families satisfies theta<=1; the small-gap optimization step is established by the analytic proof, not exercised by this replay. The previous ratio replay included two small-gap graphs. No new 683-edge witness or unrestricted root result is asserted.
