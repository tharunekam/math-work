# Trace-compatible Krylov reconstruction and bounded-energy residuals (W9061569 G21)

## 1. Forced partial root, trace completion, and hollow diagonal

Let P be real symmetric positive semidefinite of order N. Suppose prescribed input and output matrices X,Z have the same number of columns. For an admissible real symmetric root R, require R²=P and RX=Z. Such a root commutes with P. Let H be the span of the columns P^j X and P^j Z for 0<=j<N. Cayley-Hamilton makes H P-invariant; symmetry makes H^perp P-invariant too. Every admissible root must send

    P^j X -> P^j Z,    P^j Z -> P^(j+1) X.

These assignments determine its restriction to H uniquely. In particular all admissible roots agree there, even if the prescribed columns are linearly dependent. Let Pi be the orthogonal projector onto H and Q=I-Pi. Extend this forced restriction by zero on H^perp, writing D=R Pi. If K has as columns a maximal independent selection from the generating columns of H, and Y contains their corresponding assigned images, then

    Pi=K(K^T K)^(-1)K^T,    D=Y(K^T K)^(-1)K^T.

Both matrices are rational when P,X,Z are rational. These are finite computations; no eigensolver is needed. Consistency of the prescribed assignments, symmetry of D and the identity D²=P Pi can be checked directly. If they hold, the forced restriction is a symmetric square root on H (the assignments have range in H). Any symmetric square root on H^perp extends it, so these conditions give an alternative to the preceding simultaneous moment classification. If H is the full space, the admissible root is unique and given by D=Y K^(-1).

The trace condition can now be imposed **jointly** with the prescribed images. Write d_lambda for the multiplicity of eigenvalue lambda>0 of P on H^perp. The exact possible traces of symmetric roots satisfying the images are

    tr(D) + sum_{lambda>0} (d_lambda-2 a_lambda) sqrt(lambda),
    with integers 0<=a_lambda<=d_lambda.

Indeed each free eigenspace can choose independently the dimension of its negative eigenspace, and the zero eigenspace contributes zero. This is a real-root classification, not a claim of rational or integral completion. A trace-zero requirement is impossible if this finite set omits zero. Independent feasibility of trace zero and of the prescribed images is not sufficient, as section 4 proves.

For a hollow root, the free diagonal must cancel D. Cauchy-Schwarz applied to Q e_i and R Q e_i gives the necessary rational inequalities

    D_ii² <= Q_ii (P Q)_ii.

More generally the free (i,j) entry has absolute square at most min(Q_ii(PQ)_jj,Q_jj(PQ)_ii). A binary hollow completion requires its resulting off-diagonal entries to be in {0,1}. These bounds can detect impossible diagonals even when the full span condition fails.

**Application to arbitrary graphs without small residuals.** For a prescribed C4-free Gram candidate P=diag(g-1)+J-L, take X=1 and Z=g (the prescribed degree vector). Every adjacency root must have these images. If the columns 1,g,P1,Pg,P²1,P²g,... span the space, every possible root is uniquely determined by the displayed rational formula. For a genuine graph these are the usual adjacency walk columns A^j 1. In the irregular case this is a direct reconstruction from the prescribed leave and degree vector alone. This does not imply the walk span is full for arbitrary minimum-degree witnesses; for a regular graph degree-only span is just the constants.

## 2. Bounded-energy coefficient and local collision constraints

As before, let z=Aw-q1, y=Pw-qg=Az, where w is integral and g^T w=Nq, q integral. Then sum z=0 and E=sum z_i²=w^T Pw-Nq². For every subset S, the remaining coordinates must have sum -sum_{i in S} z_i. For integer x, x²>=|x|, so

    E >= sum_{i in S} z_i² + |sum_{i in S} z_i|.

In particular E>=z_i²+|z_i|. Hence at energy four all nonzero entries are units, precisely two +1 and two -1. At energy six either there are three of each sign, or the nonzero coefficients are (2,-1,-1) or (-2,1,1). For the latter assertion, if a coefficient equals 2, the others have squared sum 2 and ordinary sum -2, so every other coefficient attains x²=-x and is 0 or -1. The negative case is identical. The integer zero-sum energy is even, as x²=x mod 2. This extends the previous energy-two moment enumeration to energy four and six; the support of any residual is at most E.

There is also an exact local incidence condition not requiring spectral information. Fix a candidate z with support S and let K_S have an edge ab iff P_ab=1 (a,b distinct in S). For each vertex v, let C_v=N_A(v) intersect S. Each pair in S belongs to at most one such C_v, and belongs to one exactly when P_ab=1. Thus the nontrivial C_v (size>=2) form an edge-disjoint clique decomposition C of K_S. If c_a is the number of these cliques containing a, the number of rows whose unique support-neighbor is a equals g_a-c_a. These must be nonnegative. The number of nonempty rows is sum_{a in S} g_a - sum_{C in C} (|C|-1), at most N. For each nonzero integer alpha, the exact image histogram is

    # {v : y_v=alpha} = sum_{a:z_a=alpha}(g_a-c_a)
                       + # {C in C : sum_{a in C} z_a=alpha}.

These conditions are sufficient for existence of a binary incidence **column block** with the prescribed degrees and internal pair codegrees and the output y: create the clique rows and singleton rows, add empty rows, then assign rows to the vertices with the matching output values. This relaxed construction does not enforce symmetry or hollowness. For a local hollow symmetric test, enumerate the symmetric hollow binary block on S. It must give the prescribed y values on S; subtract its row contributions from the required degrees and codegrees on S. On outside rows apply the same clique decomposition to the remaining pair requirements, which must be 0 or 1. Matching rows to outside vertices of the required image value and, optionally, requiring row sizes at most their prescribed degrees, is a finite assignment problem. This is exact for the local columns, not for completing the remaining outside-outside edges. One may set the other edges to zero to obtain a hollow symmetric local realization when no further outside degree requirements are imposed. The necessary test applies to all actual regular and irregular graphs.

For example at energy four, each image coefficient has magnitude at most two, and there is at most one row with y=2 and at most one with y=-2, since each uses a same-sign pair of support vertices. At a positive support endpoint y<=1 and at a negative endpoint y>=-1 by hollowness. These are useful filters before higher moments. All candidates can be enumerated with at most E support indices.

## 3. Exact energy-four moment separation on the even-degree H2 scale

For k=4,b=7 start with the square binary affine incidence matrix indexed by (x,y),(s,t), x,s in {0,1,2,3}, y,t in F_7, entry 1 iff y+t=xs. Make four two-by-two switches, each removing (i,a),(j,d) and inserting (i,d),(j,a), with (i,j,a,d) given by

    (24,16,27,5), (26,4,15,24), (17,22,4,9), (14,11,9,19).

The resulting B has all row and column sums 4, binary row and column off-diagonal codegrees, det(B)=11760. P=B^T B is positive definite, defines a prescribed regular leave of order 28, degree 15, and has square determinant. The four fiber indicators all have E=4, not E=2. As in the preceding rectangular incidence argument, B supplies integer norm/sum realizations for all signed weights and BB^T supplies all the earlier numerical propagation inequalities. This proves all W103 rounded cuts, with attribution retained. Nonsingularity also implies the previous single hollow parity-gap test: E=0 would force w constant, and q odd is then impossible for even k.

For the first fiber indicator q=1, enumerate all 3*choose(28,4)=61425 energy-four residuals up to global sign. The successive target moments y^T P^(j-1)y for j=1,...,4 are (16,106,808,6534). Requiring z^T P^j z to match leaves (15037,104,2,0) sign pairs. Thus no symmetric square root of P with the prescribed row sum can give an integral residual for this weight. This order is inside the even-degree offset-zero H2 band, (k+1)^2<=N<(k+3)^2. The certificate is for one prescribed leave, not every graph at that order. We do not assert that all energy-two tests on other weights pass.

## 4. Strict separation of joint trace compatibility from independent tests

The audit supplies an explicit symmetric binary factor B of order 18, row sum 3, with exactly two diagonal ones (indices 7,11, zero based). Its square P has diagonal 3, all off-diagonal entries 0 or 1, row sum 9 and det(P)=81 since det(B)=9. Let w=e_4-e_14, q=0. Its energy is four. The exact moments (14,56,240,1078) filter all 9180 energy-four sign pairs down to (1222,17,3,1); the unique final sign pair is +/-Bw. The matrix [1,w,Pw,...,P^16 w] has exact determinant 160413108566704128. Hence any real symmetric root with row sum 3 and an integral residual on w is uniquely one of

    B,    (2*3/18) J - B.

Both are symmetric roots with the required row sum. The first has trace 2; the second has trace 6-2=4. Thus no such root is hollow, even allowing arbitrary real entries away from the diagonal. The moment constraint alone cannot detect this: B satisfies *all* moment identities for any collection of weights, with integral residuals. Nor is trace zero alone the obstruction. The explicit integer eigenvector

    v=(1,0,0,0,-1,1,-1,0,1,1,-1,-2,0,0,0,1,0,0)^T

has Bv=v, norm square 12, sum zero. The rational symmetric root R0=B-2vv^T/12 has trace zero, row sum 3 and an integer characteristic polynomial (it flips one eigenvalue +1). But R0 w is not integral. Thus the separate rational trace-zero test, even with prescribed row sum, and all integral residual moment feasibility tests pass, whereas the joint requirement fails. The binary factor also proves all signed rounded incidence inequalities and earlier numerical propagation. N is even and B nonsingular, so the single hollow parity gap passes: E=0 forces w constant, whose sum is even. Other modular and partition tests are not claimed. The example has odd degree; it is not a certificate in the restricted even-degree H2 reduction.

## 5. Irregular direct reconstruction

A second explicit symmetric binary factor in the audit has order 20, degrees 3 at 18 vertices and 4 at two vertices (indices 11,12), det(B)=166 and two loops (indices 12,19). P=B² has exactly the prescribed codegree Gram form. The matrix K=[1,g,P1,Pg,...,P^9 1,P^9 g] has determinant 242830064051. Its paired output columns are [g,P1,Pg,P²1,...,P^9 g,P^10 1]. Computing Y K^(-1) reconstructs B itself, with trace 2. Thus the prescribed degree vector and Gram matrix alone exclude every hollow symmetric root, without finding a small residual. A separate trace-zero root exists by flipping eigenvalue 1, but it fails the prescribed degree image. Both this irregular example and the regular trace example have genuine same-order, same-degree-histogram positive controls obtained by replacing the two loops by the original edge. The histogram alone does not exclude these orders.

## 6. Scope and reproducibility

The companion audit uses exact integer and rational arithmetic for determinants, moment enumeration, rational projections, local collision ledgers, and genuine graph controls. It does not infer a kernel verdict from numerical spectra. The separate Lean module ResidualTrace.lean formalizes the universal coordinate energy budget, exact energy-four counts, energy-six coefficient bound, commuting Krylov iteration and the trace arithmetic; the full real-matrix classification and local clique decomposition are mathematical proofs, not fully Lean formalized. These are finite separations and universal necessary conditions, not an infinite forbidden-order theorem. The central open obstacle is forcing a suitably restrictive walk span or sparse integral incidence residual in arbitrary minimum-degree witnesses. No new prize submission is warranted. No independent external novelty claim is made.
