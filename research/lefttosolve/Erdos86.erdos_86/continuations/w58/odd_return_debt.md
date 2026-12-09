# Relative odd-return and directional-information debt

Status: written mathematics, independently executed exact rational replay. Not a new Lean certificate or a proof of CofinalSparseWitnesses.

Use the finite face-family notation of face_ratio_stationarity.md: positive global excess delta and vacancy v, lambda=delta/v, common price cap B, local half-retention price A_F, debt d_F=B-A_F>=0, and theta=4 E d_F/delta. On a positive-vacancy m-face put mu_ij=q_ij/[m(m-1)v_F], mu_i=sum_j mu_ij, and restrict to the directions with mu_i>0. E_v denotes vacancy-biased face expectation with weight v_F/v. Write P_ij=mu_ij/mu_i, a reversible Markov transition on the active directions, and W(i,j)=P_ij/mu_j. This is the likelihood ratio of the ordered vacancy-pair distribution relative to its product marginal, not the original uniform-axis vacancy frequency. The distinction matters when v tends to zero.

## Sharp one-sided test

For any g_i in [0,1], put c=sum_i mu_i g_i and h_i=g_i-c (zero on inactive directions). Then |h_i|<=1. Retaining independently with probabilities 1/2+h_i/2 or 1/2-h_i/2 gives average expected price A_F-lambda*v_F/4 times the normalized quadratic form of h, i.e.

    (E price_+ + E price_-)/2
       = A_F - (lambda*v_F/4) [sum_ij mu_ij g_i g_j - c^2].

Here the linear terms cancel; the marginal identity uses both marginals of the symmetric coupling. Both prices are at most B. Consequently, with e_F=4d_F/(lambda*v_F),

    sum_ij mu_ij g_i g_j >= (sum_i mu_i g_i)^2 - e_F.        (1)

E_v e_F <= theta, with inequality rather than equality because zero-vacancy faces can have positive debt. This factor uses one-sided marks g in [0,1] rather than arbitrary signed marks recentered and divided by two.

## Odd return traces, uniform in the walk length

For ell>=1 let W_ell(i,j)=(P^ell)_ij/mu_j. It is symmetric by reversibility and its row means against mu equal one. Set

    a_K = sum_ij mu_i mu_j (W(i,j)-K)_+,  K>=1.
    a_K(ell) = sum_ij mu_i mu_j (W_ell(i,j)-K)_+.

These are clipped likelihood-ratio masses, in [0,1]. For ell>=2 the formula W_ell(i,j)=sum_k (P^(ell-1))_ik W(k,j) and Jensen for the convex positive-part function show a_K(ell)<=a_K, since mu is stationary. No spectral approximation or bound on the number of directions is used.

Use g_j=min(W_ell(i,j),K)/K in (1) separately for every active i. The nonnegative pair weights imply that replacing the clipped factors on the left by W_ell can only increase the quadratic form. Multiply by K^2, average with weight mu_i, and apply Jensen to the squared row means:

    tr(P^(2ell+1)) >= (1-a_K(ell))^2 - e_F K^2
                    >= (1-a_K)^2 - e_F K^2.                 (2)

The exact trace identity here is
sum_ijk mu_i mu_jk W_ell(i,j)W_ell(i,k)=sum_ijk (P^ell)_ij P_jk (P^ell)_ki.
It follows by reversibility; the trace is not divided by the dimension. In particular ell=1 is the normalized weighted triangle return count. It vanishes precisely when the positive pair support has no triangle. Equation (2) also applies to a length ell chosen separately in every face, with no upper bound on ell. Vacancy-biased averaging and Jensen give

    E_v tr(P^(2ell+1)) >= (1-E_v a_K)^2 - theta K^2.         (3)

These normalized odd traces may exceed one; no upper bound of one is being asserted. Unlike the earlier unnormalized fixed-vacancy clique test, this estimate has relative error theta and can be used at vanishing v, provided the likelihood-ratio tails are controlled.

## Entropic dichotomy

Let I_F=sum_ij mu_ij log W(i,j) (zero terms omitted), the relative entropy of the pair law against its product marginal. Since x log x>=-1/e for x>=0, the positive tail satisfies

    I_F >= a_K log K - 1/e,   K>1.                          (4)

Indeed a_K <= sum_{W>K} mu_ij and the contribution of W>K to I_F is at least log K times that mass; the only negative contributions have W<1. Thus along any face family with theta->0 and bounded E_v I_F, choosing K=theta^(-1/4) in (3) gives liminf E_v tr(P^(2ell+1))>=1, uniformly in ell. More generally asymptotic uniform integrability of W against the product marginal suffices (take fixed K, let theta->0, then K->infinity).

Conversely if E_v tr(P^(2ell+1))<=1-gamma, 0<gamma<=1, and 0<theta<gamma/2, choose K=sqrt(gamma/(2theta)). Equations (3)-(4) imply

    E_v a_K >= 1-sqrt(1-gamma/2),
    E_v I_F >= [1-sqrt(1-gamma/2)] log K - 1/e.             (5)

In particular a persistent normalized odd-return deficit forces a fixed fraction of vacancy-pair mass at likelihood ratios growing as theta^(-1/2), and divergent directional mutual information. If the trace is zero throughout the vacancy-biased law, use K=theta^(-c) for any fixed 0<c<1/2; then E_v a_K>=1-theta^(1/2-c). It follows that liminf E_v I_F/log(1/theta)>=1/2. This does not follow from the earlier bound on chromatic number alone; high-chromatic diffuse support may have no triangles.

## Actual cube vacancy normalization and a scale obstruction

Write vbar_F=(m-1)v_F/m and h_i=m mu_i. Then W(i,j)=q_ij/(vbar_F h_i h_j) on the active support, and 0<=q_ij<=1. Therefore

    I_F = E_pair log q_ij - log vbar_F - 2 sum_i mu_i log h_i
        <= log(1/vbar_F),

because the last sum is a relative entropy against uniform directions. Jensen under the vacancy-biased law gives E_v I_F <= log(1/vbar), where vbar=(m-1)v/m, since E_v (1/vbar_F)<=1/vbar. A more quantitative tail bound follows: if h_i,h_j>=b, W<=1/(vbar_F b^2), and mu{h_i<b}<=b. Taking b=(K vbar_F)^(-1/2) yields

    a_K <= min(1,2/sqrt(K vbar_F)),
    E_v a_K <= min(1,2/sqrt(K vbar)).

The last inequality uses Cauchy or Jensen with E_v (1/vbar_F)<=1/vbar. Consequently theta=o(v^2) would force the lower bound one for every odd normalized return trace, even for growing ell: choose K so K v->infinity and theta K^2->0.

There is a separate exact triangle-free bound. When the support is triangle-free, put g_j=q_ij for each (uniformly chosen) direction i. Its quadratic term in (1) is zero, so sum_j mu_j q_ij <= sqrt(e_F). Averaging over i gives

    sqrt(e_F) >= (1/m) sum_ij mu_j q_ij
               = vbar_F * (1/m) sum_j h_j^2 >= vbar_F.

Hence if all positive-vacancy sampled faces have triangle-free support,

    theta >= E_v e_F >= E_v vbar_F^2 >= vbar^2.             (6)

These tests do not prove geometric triangle-freeness or bounded likelihood-ratio tails. The all-constant diffuse direction table satisfies the limiting odd-trace test. No bound of theta relative to v^2 is currently available at the ratio-optimal diagonal sequence. The unrestricted root remains open.

## Independent replay

odd_return_debt_replay.js uses exact reduced BigInt fractions, powers of the transition matrix, the independent weighted quadratic trace identity, clipping and contraction, and exhaustive deterministic retention caps. On actual Q3-Q5 graphs it constructs every retained-row graph explicitly, checks square-freeness and exact price, and for positive-surplus/vacancy cases checks the two marked retention expectations directly. Synthetic complete and bipartite tables are included. The entropy implications above are analytic; no numerical entropy calculation is represented as exact. A new pinned run must be read before remote acceptance is claimed. This does not produce a 683-edge witness or a Lean proof of the exact root.
