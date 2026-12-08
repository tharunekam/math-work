# A quantitative support obstruction for vacancy-price stationarity

Status: written mathematics and a separate integer/rational replay. The exact root remains open. The following strengthens the integer face-size obstruction in face_ratio_stationarity.md by a factor of order theta^(-2) when the relative price gap theta tends to zero. No new unrestricted density upper bound or kernel certificate is claimed.

## 1. A zero-diagonal probability coupling has a negative bounded quadratic test

Let M be a symmetric nonnegative m-by-m matrix with diagonal zero, sum of all entries one, and k positive unordered pairs. Write mu_i=sum_j M_ij and A=M-mu mu^T. Define

    T(M)=max_{b in {-1,1}^m} (-b^T A b).
    d=sum_i mu_i^2.

Then

    T(M) >= d >= 1/m,
    T(M) >= ||M||_F / sqrt(30) >= 1/sqrt(60k) >= 1/(8 sqrt(k)).     (7)

Here the Frobenius norm is the square root of the sum of squared matrix entries. In particular k>=1.

Proof. For independent uniform signs eps_i, let X=2 sum_{i<j} A_ij eps_i eps_j, so eps^T A eps=-d+X. Put sigma^2=4 sum_{i<j} A_ij^2=2||A_off||_F^2, where A_off is A with the diagonal set to zero. Orthogonality gives E X=0 and E X^2=sigma^2.

We give a direct elementary fourth-moment bound. For any real coefficients c_e on unordered pairs, Y=sum_e c_e eps_i eps_j, and S=sum_e c_e^2, only monomials with even degree at each vertex contribute to E Y^4. These are a single edge four times, two distinct edges twice each, or four distinct edges forming a simple cycle of length four. Thus, with C the symmetric matrix whose entries off the diagonal are |c_ij| and whose diagonal is zero,

    E Y^4 <= sum_e c_e^4 + 6 sum_{e<f} c_e^2 c_f^2
             + 24 sum_{unoriented simple 4-cycles} product_{e in cycle}|c_e|
          <= 3 S^2 + 3 tr(C^4)
          <= 15 S^2.

Each simple cycle has eight oriented choices of a rooted closed walk, all terms of tr(C^4) are nonnegative, and tr(C^4)<=tr(C^2)^2=4S^2 by the real symmetric spectral theorem (or the Frobenius product bound). This establishes the asserted fourth-moment inequality without an asymptotic or independence assumption on the pair table.

Hölder gives E|X| >= (E X^2)^(3/2)/(E X^4)^(1/2) >= sigma/sqrt(15) if sigma>0. When sigma=0 the inequality is trivial. Since E X=0, E(-X)_+=E|X|/2. Hence -min X>=sigma/(2sqrt(15)) and

    T(M) = d-min X >= d+||A_off||_F/sqrt(30).

In particular d<=T(M). By the triangle inequality applied off the diagonal,

    ||M||_F <= ||A_off||_F+||(mu mu^T)_off||_F
             <= sqrt(30)(T(M)-d)+d <= sqrt(30)T(M).

Finally 2k entries of M are positive; their sum is one, so 1<=2k||M||_F^2. Also 1=(sum mu_i)^2<=m d. This proves (7). The order 1/sqrt(k) cannot be improved for arbitrary such couplings: for the uniform complete graph on m vertices, k=m(m-1)/2 and T(M)=1/(m-1) when m is even, by minimizing the square of the sign sum. For m odd the minimum sign-sum square is one and T(M)=(m+1)/m^2. These are statements about probability matrices, not constructions of ratio-optimal hypercube graphs.

## 2. Application to actual random coordinate faces

Use the exact geometric normalization of face_ratio_stationarity.md: G is square-free, delta=p-1/2>0, v>0, lambda=delta/v, F a uniform m-dimensional coordinate face, B any common cap on excess minus lambda times vacancy over all deterministic parity-row replacements of all faces, and theta=4(B-delta/4)/delta. Let S_m=binom(m,2)2^(m-2), K_F the integer number of vacant geometric squares in F, and k_F the number of distinct unordered direction pairs supporting at least one such square. Thus k_F<=K_F and v_F=K_F/S_m, E v_F=v.

On F with v_F>0, M_F(i,j)=q_Fij/(m(m-1)v_F) is precisely a symmetric zero-diagonal probability coupling; its marginal is r_Fi/(m v_F). Use the maximizing sign mark in (7) separately on each face (finite choices allow a deterministic tie-break). Set T_F=0 on the zero-vacancy faces. The centered covariance comparison (5) of face_ratio_stationarity.md gives

    E[v_F T_F]/v <= 4 theta.                                    (8)

Indeed the centered mark (b-c)/2 is allowed by the row-replacement cap, and pointwise v_F T_F<=16 d_F/lambda where d_F=B-A_F. Averaging and E d_F=theta*delta/4 give (8). This works for every finite face family, not just in the small-gap regime.

Let M0=S_m v=E K_F>0. From (7)-(8) we obtain

    theta >= 1/(4m),                                            (9)
    E sqrt(K_F) <= 32 theta M0.                                 (10)

The first uses T_F>=1/m whenever v_F>0. For the second use T_F>=1/(8sqrt(k_F))>=1/(8sqrt(K_F)), so v_F T_F>=sqrt(K_F)/(8S_m); the same inequality holds at K_F=0 by zero convention.

Since sqrt(x)>=1-|x-1| for every x>=0, put L=max(0,1-E|v_F/v-1|). Then E sqrt(K_F)>=sqrt(M0)L. Consequently the exact support-sensitive face window is

    S_m v >= L^2/(1024 theta^2).                                (11)

By (9) theta is strictly positive. In the regime theta<=1 the earlier concentration inequality gives L>=max(0,1-2theta-2sqrt(theta)), and therefore

    S_m v >= (max(0,1-2theta-2sqrt(theta)))^2/(1024 theta^2).      (12)

All inequalities are finite. In particular for theta->0 one needs S_m v >= (1-o(1))/(1024 theta^2), as opposed to just S_m v>=1-o(1). Since a hypothetical ratio-optimal sequence satisfies lambda^2 v=4R with R->C>0, it must have S_m >= (1-o(1))lambda^2/(4096 C theta^2), as well as m>=1/(4theta). This is a restriction on the rate at which the finite price maxima can approximate their limiting value, not an estimate establishing that approximation.

There is also a distinct-axis support constraint. In the vacancy-biased probability law on faces (density v_F/v relative to the uniform face law), (7)-(8) give E_v[1/sqrt(k_F)]<=32 theta, so Jensen gives E_v k_F>=1/(1024 theta^2) and Pr_v(k_F<=h)<=32 theta sqrt(h) for h>=1. Thus a family with only a bounded number of vacant direction pairs per face cannot become ratio-optimal, even if each such pair supports many geometric vacancies.

## 3. Independent exact checks

vacancy_support_window_replay.js uses integer unordered-pair counts, constructs the centered matrix with common denominator (2K)^2, exhausts all sign marks, and checks the second/fourth moments and the squared Frobenius and support inequalities without floating-point operations. It separately enumerates literal labelled Q3 graphs, deterministic greedy Q4/Q5 graphs and the existing 55-edge/one-vacancy Q5 witness. For positive-surplus, positive-vacancy inputs it constructs all coordinate faces and every deterministic replacement, computes the actual price cap with reduced BigInt rationals, and checks the local covariance debts, their average and the squared form of (11) using observed L. The replay's 54 positive-window checks are exact, but none of its families satisfies theta<=1/16, so it does not experimentally validate the asymptotic small-gap regime. The proof of (12) is the analytic argument above. No 683-edge Q8 graph is asserted.

Run node vacancy_support_window_replay.js and compare stdout against vacancy_support_window_replay.json.
