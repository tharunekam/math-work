# Balanced-slice vacancy-price debt and finite face-scale obstruction

Status: written proof, independent exact integer replay, not a new Lean certificate. The unrestricted CofinalSparseWitnesses obligation is open. This strengthens the finite dimension floor in vacancy_support_window.md and quantifies deviations from that floor. All prices and vacancy fractions below use geometric squares, rather than the rooted normalization.

## 1. Exact dimension floor from retaining a fixed number of rows

Use the face-family notation of face_ratio_stationarity.md. The original graph has mean surplus delta>0 and vacancy v>0; lambda=delta/v; B caps excess minus lambda times vacancy on all parity-row replacements of every m-face, and theta=4B/delta-1. For a uniform k-subset S of the m axes, the exact conditional expected price is

    A_F(k) = (k/m) delta_F - [k(k-1)/(m(m-1))] lambda v_F.

Every replaced graph is square-free. Averaging over faces gives E A_F(k)=delta*k(m-k)/(m(m-1)). Consequently

    theta >= 1/(m-1)   (m even),       theta >= 1/m   (m odd).       (1)

This holds even for the local cap on only the replacements of these particular faces. It improves the earlier 1/(4m) floor without any information about positive vacancy support. The bound follows by maximizing k(m-k), and is sharp for unrestricted algebraic row tables (uniform positive directional surplus and uniform pair vacancy), not necessarily for actual cube graphs.

## 2. Exact harmonic decomposition on the half slice

Suppose m=2k>=4. In an individual face write delta_i and q_ij as usual, with q_ii=0. Write r_i=sum_{j!=i} q_ij/(m-1), delta_F=mean delta_i and v_F=mean r_i. For i!=j set

    a_i=(m-1)(r_i-v_F)/(m-2),
    w_ij=q_ij-v_F-a_i-a_j.

Then sum a_i=0 and each off-diagonal row sum of w vanishes. Set

    c_i=[delta_i-delta_F-lambda(r_i-v_F)]/m,
    d_ij=-2 lambda w_ij/[m(m-1)]  (i<j),  d_ji=d_ij, d_ii=0.

The centered price of the deterministic replacement retaining the k-subset S is exactly

    X(S)=price(S)-A_F(k)=sum_{i in S} c_i + sum_{i<j in S} d_ij.       (2)

Indeed the pair potential a_i occurs k-1 times, and 2(k-1)=m-2. The linear and quadratic terms have zero mean and are orthogonal on the uniform k-slice: the coefficients of every c_i in their cross moment vanish using sum d_ij=0 and the zero row sums of d. Let C=sum c_i^2, D=sum_{i<j} d_ij^2. With pi_j=(k)_j/(m)_j (falling factorial), the slice variance is

    E X^2=(pi_1-pi_2) C+(pi_2-2 pi_3+pi_4) D
         =m C/[4(m-1)]+m(m-2) D/[16(m-1)(m-3)].                 (3)

For the quadratic variance, unordered pairs of distinct edges sharing a vertex contribute total product -D; unordered pairs of disjoint edges contribute D/2. These follow respectively by squaring the zero row sums and the zero total sum of d. Thus (3) follows by multiplying by the probabilities that their union lies in S.

## 3. One-sided debt controls both harmonic components linearly

In any fixed face let B be the same cap as in section 1. We show

    sqrt(C+D) <= 96 [B-A_F(k)].                                  (4)

To sample a uniform k-subset, first choose a uniform perfect matching H of the m axes, then independently select one endpoint of each pair by a fair sign. Conditional on H, subtract the conditional mean M_H of X. The result Y is a sum of homogeneous linear and quadratic polynomials in the independent signs. The row-sum identities eliminate any linear terms from the quadratic part: the total d weight from either endpoint to vertices outside its pair is the same, namely -d_ij for a matched pair ij.

In detail, if H's pairs are (i,j), (r,s), etc., the conditional mean is M_H=-(1/4)sum_{ij in H} d_ij, the linear coefficients are (c_i-c_j)/2, and the quadratic coefficients between two distinct pairs are (d_ir-d_is-d_jr+d_js)/4. Their conditional variance sigma_H^2 is the sum of the squares of these coefficients. By Cauchy on each difference,

    sigma_H^2 <= C/2+D/4.

All matching means average to zero. Distinct disjoint edges occur together in the matching with probability 1/[(m-1)(m-3)], each single edge with probability 1/(m-1). The disjoint product identity from section 2 therefore gives

    E M_H^2=(m-2) D/[16(m-1)(m-3)].

By total variance and (3),

    E sigma_H^2=m C/[4(m-1)]+(m-2)D/[16(m-3)]
                >= C/4+D/16.

In particular max_H sigma_H^2 <= 4 E sigma_H^2. If the latter is positive, sigma_H^2 <= (2 sqrt(E sigma_H^2)) sigma_H pointwise. Averaging shows E sigma_H >= sqrt(E sigma_H^2)/2 >= sqrt(C+D)/8. The zero-variance case is immediate.

A linear Rademacher polynomial has fourth moment at most three times its squared variance, by expanding the fourth power. A homogeneous quadratic polynomial has the analogous bound fifteen, by the even-monomial expansion in vacancy_support_window.md. The two polynomials are orthogonal. Minkowski in L4 and Cauchy imply E Y^4 <= (sqrt(3)+sqrt(15))^2 sigma_H^4 <=32 sigma_H^4. Interpolation (Holder) yields E|Y|>=sigma_H/sqrt(32) when sigma_H>0. Since E Y=0, max Y>=E|Y|/2. Each deterministic outcome has X<=B-A_F(k), so

    B-A_F(k)-M_H >= sigma_H/(2 sqrt(32)).

Average over H and use E M_H=0 and the lower bound on E sigma_H. This proves (4), with 16 sqrt(32)<96. The proof concerns actual parity replacements when applied to a graph, but the slice inequalities are valid for arbitrary real linear and symmetric pair coefficients.

Combining (1) and (4) gives the exact face-family bound

    E_F sqrt(C_F+D_F) <= 24 delta [theta-1/(m-1)]   (even m>=4).  (5)

In particular at equality in the even dimension floor, every face has the same A_F(k)=B, centered row surplus equals lambda times centered vacancy marginal, and the off-diagonal vacancy table is additive, q_ij=v_F+a_i+a_j. The conclusion follows because all face debts are nonnegative and the face law has full finite support. The converse is asserted only for the half-slice cap, not for every other subset size. A uniformly constant row/pair table with lambda v=delta achieves the full cap at k=m/2, showing the algebraic floor itself cannot be improved by these tests alone.

This is a finite stability result at the *excess over the discrete floor*, rather than the earlier bound by theta or sqrt(theta). Its harmonic norms are unweighted Euclidean sums in the displayed normalization, not the full normalized covariance operator. In high dimension those norms may be small for a diffuse nonzero table, so (5) does not exclude hypothetical ratio-optimal sequences.

## 4. A larger necessary dimension scale for the global finite price cap

When B is the global optimum P_m(lambda)-1/2 rather than just the local replacement cap, the known covered switching template of finite_headroom_exchange.md gives

    B >= h_m = binom(m-1,floor((m-1)/2))/2^m.

It has zero vacancies, so this lower bound is independent of the price. Since lambda*delta=4R, where R=delta^2/(4v), we have

    (1+theta) R >= lambda h_m.                                  (6)

Stirling's formula gives h_m~1/sqrt(2 pi m). For a hypothetical sequence with lambda->infinity, R->C_*>0 and theta->0 at this global face cap, necessarily

    liminf m/lambda^2 >= 1/(2 pi C_*^2) >=128/pi,

using C_*<=1/16 from the signed-degree bound. Here C_* is the limiting optimal vacancy ratio, not the linear-component norm C in section 2. This scale is much larger than the logarithmic integer-vacancy window when theta does not shrink exceptionally fast. It is a *necessary lower bound on face dimension*, not an upper convergence-rate estimate. It cannot establish the contradiction by itself.

## 5. Exact replay and outstanding work

balanced_slice_debt_replay.js uses a common integer scale for the harmonic decomposition, tests every subset and every perfect matching and conditional sign vector in the chosen tables, checks the exact slice and conditional variances, fourth moments and one-sided bound, and independently constructs literal parity replacements of actual cube graphs. It includes all ternary pair tables on four axes for two linear profiles, deterministic larger tables, uniform equality controls, greedy Q4/Q6 graphs and all ten Q4 facets of the existing 55-edge/one-vacancy Q5 witness. The replay uses no floating arithmetic in the identities. It has 1,623 tables, 12,324 half-slice values, 8,547 matchings, 75,828 conditional sign values and 2,208 actual replacements of 102 cube graphs. Of these graphs 23 have positive surplus and vacancy; none attains the exact theta floor. The general face-family averaging and Stirling asymptotics are analytic. No 683-edge witness, exact root proof or upstream submission is claimed.

Next: try to combine a quantitative geometric lower bound for the half-slice harmonic residual with a finite price convergence estimate; do not mistake the necessary global dimension scale (6) for such an estimate. The corrected canonical MarkedReplacement Lean check is a separate pending run.
