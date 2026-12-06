# Triangle-support stability at the conference bound

Independent W16 support, following BoundaryWeightedAnchorDeficit.md. This is a quantitative support-profile consequence of the classical Goodman triangle identity and the previously developed W16 ConferenceBound/ConferenceEquality framework, not a new conference bound or a claimed solution of Erdős 77. It sharpens the specific seven-profile example in the preceding note and treats near-saturation for all monochromatic triangles simultaneously.

Let a two-coloured complete graph have n >= 2 vertices. Let c_e be the number of common neighbours in the colour of edge e, and assume c_e <= T for every edge. Put delta_e=T-c_e, D=sum_e delta_e, q_v=2d_R(v)-(n-1), Q=sum_v q_v^2, and s=4T+5-n. Let M be the number of monochromatic triangles. Goodman's exact identity (equivalently the signed-degree triangle identity in the W16 ConferenceBound.lean source) gives

    24 M = n(n-1)(n-5)+3Q.
    8D+3Q = n(n-1)s.                                      (1)

For the second equality use 3M=sum_e c_e=T*n(n-1)/2-D. In particular s>=0.

Fix a monochromatic triangle S={1,2,3} of colour C. For each A subset S let x_A be the number of exterior vertices with C-neighbourhood in S exactly A. Let t=x_{123}, and let sigma_i=q_i if C is red, -q_i if blue. Put delta_ij=T-c_ij for its three edges. The incidence identities are

    x_ij+t=c_ij-1,
    x_i+x_ij+x_ik+t=d_C(i)-2,
    sum_A x_A=n-3.

Compare x to a reference profile y(t) of total size 4T+2:
    y_empty=y_12=y_13=y_23=T-1-t,
    y_1=y_2=y_3=2+t,
    y_123=t.
It is nonnegative since the third triangle vertex and its t exterior common neighbours all count toward c_ij<=T. No realizability of the reference profile is asserted. With e_A=x_A-y_A we have the exact reconstruction

    e_ij=-delta_ij, e_123=0,
    2e_i=sigma_i-s+2delta_ij+2delta_ik,
    2e_empty=s-(sigma_1+sigma_2+sigma_3)-2(delta_12+delta_13+delta_23).    (2)

These follow by substitution using 2d_C(i)=n-1+sigma_i. Consequently, with L(S)=sum_A |e_A|,

    L(S) <= 4 sum_{e in S} delta_e + sum_{v in S}|q_v| + 2s.            (3)

This uses the triangle inequality separately for the three singleton deviations and the empty-support deviation. Each pair deficit occurs once directly, twice in singleton errors and once in the empty error.

Summing (3) over both colours' monochromatic triangles, each edge contributes c_e<=T times. Each vertex participates in (sum_{e incident v}c_e)/2 <= (n-1)T/2 monochromatic triangles. Thus

    sum_S L(S) <= 4TD + ((n-1)T/2) sum_v |q_v| + 2sM.                (4)

Cauchy-Schwarz and (1) give sum_v |q_v|<=n sqrt((n-1)s/3). If n>5, M>=n(n-1)(n-5)/24, so

    (sum_S L(S))/M <= 12T/(n-5) [s+sqrt((n-1)s/3)] + 2s.             (5)

For any sequence n->infinity with s=o(n), T=(n+s-5)/4, the average profile L1 error is o(n). Markov implies that for each fixed epsilon>0 the fraction of monochromatic triangles with L(S)>=epsilon*n tends to zero. This does not force a given prescribed triangle to be good or fix the triple parameter t. It is absolute profile stability at the conference boundary; it is not separated-scale control.

## Exact diagonal application

At n=17 in a (4,4)-avoider, T=R(2,4)-1=3 is a cap in both colours. Hence s=0; by (1), every edge saturates and every degree is 8. Every monochromatic triangle has t=0, since a same-colour exterior common neighbour would complete a K4. Formula (2) then gives all seven non-full same-colour support cells exactly 2, and the full cell zero. Equivalently the seven nonempty opposite-colour support cells are exactly 2 and the empty cell zero.

Therefore of the seven ordered profiles surviving the earlier local pin constraints, the sole possible profile is (2,2,2,2,2,2,2). In particular the three five-singleton profiles previously left undecided are also impossible. This does not classify all graph edges or establish graph uniqueness. The exact profile is realized by the classical Paley17 graph; no novelty for the known conference structure is claimed.

## Verification scope

Run node check_triangle_profile_stability.js. The exhaustive finite tests use the actual maximum same-colour codegree for each graph, and include Paley graphs of orders 5,13,17,29,37. The test checks (1), all seven reconstruction equations, local and aggregate integer inequalities, and the Paley17 profile. This is finite numerical corroboration of the written proof, not kernel acceptance. TriangleProfileStability.lean formalizes the scalar reconstruction and L1 transfer only; it is a draft pending the pinned hosted gate, not the graph theorem. The W16 primary branch and lease remain untouched; the full Ramsey limit and value are unresolved.
