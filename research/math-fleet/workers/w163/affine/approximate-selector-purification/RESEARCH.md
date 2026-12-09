# Quantitative purification of approximate idempotent selector directions

W163 / Erdős 161(i), independent review from pinned checkpoint c1fbf4aeaee308b5439124c287cd9438915d4704, generation 27. The live operations claim remains with w163-erdos161-triple-constraints (expiry 2026-12-09T10:45:00Z at inspection); no offered W163 support scope was found. This branch does not edit the live worker or either registry. This theorem addresses the approximate-selector extraction question left by d03fc6ed989899e039eff7abaea8cc7ada9dc0fa. It is not a solution of the Ramsey endpoint.

## 1. Main result

Let V be an n-dimensional symplectic space over F_2 with form M. Let A_x=P+E_x (x in H, a binary parameter space), where E is linear and the forms M A_x are alternating. All these operators and all directions are self-adjoint for M. Define F_x=A_x^2+A_x and mu=average_x rank F_x. Choose s>=1 directions h_i (not necessarily independent for the purification lemma), E_i=E_(h_i), and nu_i=rank(E_i^2+E_i). Put L=2^s.

There exists a nondegenerate symplectic subspace Z=orthogonal direct sum of Z_alpha (alpha in F_2^s), with

    c=codim_V Z <= min(n, 4 L s (s mu + sum_i nu_i)).              (1)

Each E_i preserves Z and acts on Z_alpha as alpha_i I. The compressed operators A'_x=pi_Z A_x|Z are block diagonal in this same decomposition, for EVERY x in the original affine parameter family. Thus all forms M, M A_x vanish on the span of one vector from each nonzero Z_alpha. Unlike a successive local rounding argument, the cost is O(2^s s^2 (mu+mean nu_i)), not a constant-to-the-s recurrence with an amplified defect at each step. The result does not depend on dim H or on the number of original A_x. Moreover average rank((A'_x)^2+A'_x)<=mu+c.

The point is simultaneous exact extraction of prescribed approximate selectors from a general affine family, not the claim that every bounded-defect affine family contains many such directions.

## 2. Exact rank-metric spectral rounding and derivative budgets

For any self-adjoint E, let Q be the projection onto the generalized 1-eigenspace ker(E+I)^N along im(E+I)^N for sufficiently large N (Fitting decomposition). The two summands are M-orthogonal: ker of a self-adjoint map is the orthogonal complement of its image. Both summands are nondegenerate since they are complementary. Hence Q is self-adjoint and idempotent, and M Q is alternating (M(Qv,v)=M(Qv,Qv)=0). On ker(E+I)^N, E is invertible; on im(E+I)^N, E+I is invertible. Both spaces are E-invariant. Therefore

    rank(E+Q)=rank(E(E+I))=rank(E^2+E).                            (2)

In particular the rounded direction Q_i is at EXACT rank distance nu_i from E_i; no field extension or diagonalizability assumption on E_i is needed.

Use [B,C]=BC+CB in characteristic two. Direct expansion gives

    [A_x,E_i]=F_(x+h_i)+F_x+E_i^2+E_i,
    [E_i,E_j]=F_x+F_(x+h_i)+F_(x+h_j)+F_(x+h_i+h_j).

Translation preserves the uniform measure on H. Subadditivity of rank gives

    average_x rank[A_x,E_i] <= 2 mu + nu_i,
    rank[E_i,E_j] <= 4 mu,
    rank[Q_i,Q_j] <= 4 mu + 2 nu_i + 2 nu_j.                       (3)

The last inequality expands the difference of the two commutators into [Q_i+E_i,Q_j]+[E_i,Q_j+E_j], each bounded by twice the rank of the corresponding error. Conversely nu_i <= 2 mu + average_x rank[A_x,E_i]; thus small average base-family commutator and small direction defect are interchangeable up to 2 mu.

## 3. Simultaneous invariant purification with a normal-form closure

Let R0 be the sum of the images of all E_i+Q_i and [Q_i,Q_j], i<j. Put

    B = sum_i nu_i + sum_(i<j)(4 mu + 2 nu_i + 2 nu_j)
      = 2s(s-1) mu + (2s-1) sum_i nu_i.

Then dim R0<=B. Define R_i=R_(i-1)+Q_i R_(i-1) successively for i=1,...,s. R_i is invariant under each Q_j with j<=i. Proof by induction: Q_i is idempotent, so preserves R_i. If j<i, Q_j preserves R_(i-1) by induction, and Q_j Q_i r=Q_i Q_j r+[Q_i,Q_j]r is in R_i because the last term belongs to R0. This proves invariance without an exponentially long sequence of error propagation operations. R_s is exactly the span of the 2^s ordered square-free products of Q_i applied to R0. Its dimension is <=L B.

All Q_i are self-adjoint, so R_s^perp is invariant under them. The errors E_i+Q_i and [Q_i,Q_j] are self-adjoint (the latter because the adjoint reverses the two summands). Their images lie in R_s. Therefore they vanish on R_s^perp: M(Tv,w)=M(v,Tw)=0 for every w and v in R_s^perp, and nondegeneracy gives Tv=0. Consequently the Q_i commute exactly there, and E_i equals Q_i there. Decompose R_s^perp into simultaneous eigenspaces, using the commuting idempotents Q_i and I+Q_i. Distinct eigenspaces are M-orthogonal by self-adjointness. In each choose a complement to the radical of the restricted form, which is nondegenerate. Their orthogonal sum U has codimension

    c1 <= dim R_s + dim rad(R_s^perp) <= 2 dim R_s <= 2 L B.        (4)

These complements are invariant under all E_i because each E_i is scalar on each joint eigenspace. Thus U and U^perp are E_i-invariant. Compress A_x to U. The commutator with E_i|U is exactly the compression of [A_x,E_i]. Its rank has mean <=2 mu+nu_i by (3); importantly the cost c1 has NOT been added to this bound.

## 4. Rectangular affine mean-rank lemma

For an affine family of rectangular bilinear forms B_x on X times Y of uniform mean rank beta, there are X'<=X, Y'<=Y with all B_x|X' times Y'=0 and

    codim X' + codim Y' <= 4 beta.                                (5)

Proof: choose a nonzero direction D of rank r. Let X0,Y0 be its left and right kernels, both of codimension r. For any B put d=rank(B|X0 times Y0). Choose an invertible d-square minor of the restricted form, and extend its row and column bases within X0,Y0. The same minor occurs in B+D. Use simultaneous row and column elimination against it, with operations preserving D since the pivot rows and columns are in the two kernels. Both forms split off the same d-square invertible pivot; their residual difference retains rank r. Thus rank B+rank(B+D)>=2d+r. Average over x, using translation by D, to get beta_new<=beta-r/2 on X0 times Y0. Each such step costs 2r in total codimension, at most 4 times the drop in beta. Iterate until constant. Kill the remaining single form on one side at cost beta_final. Total cost <=4 beta_initial-3 beta_final <=4 beta_initial. This extends the prior alternating mean-rank compression to genuinely rectangular families and keeps the two sides separate. It also handles a noninjective affine parameterization.

## 5. Remove every cross-block form without amplifying the original defects

Write U as orthogonal direct sum of joint eigenspaces U_alpha, already nondegenerate. For each level i=1,...,s, and each prefix p of i-1 bits, group the leaves with prefix p into two children X_p,Y_p distinguished by bit i. On them consider B_x(u,v)=M(u,A_x v). This rectangular affine family has mean rank <=mu+nu_i/2. Indeed its matrix is a submatrix of the off-diagonal rectangle of A'_x across the entire E_i=0 / E_i=1 cut. By self-adjointness the two off-diagonal rectangles have the same rank, and the commutator with E_i has rank exactly twice that rank. Use the original commutator bound on U from (3).

Apply (5) independently at every node ON THE ORIGINAL child spaces of U. This provides X'_p,Y'_p costing <=4(mu+nu_i/2) in summed codimension. For each leaf intersect all the constraints involving that leaf (one per level). Restricting a codimension-d constraint to a leaf costs at most d. Each child contains at most 2^(s-i) leaves, and there are at most 2^(i-1) nodes at level i. Thus the total leaf codimension charged at level i is at most 2L(mu+nu_i/2). After intersecting all levels, choose a nondegenerate complement to the radical inside each resulting leaf subspace: this at most doubles the codimension because the original U_alpha is nondegenerate. The resulting Z has additional cost

    c2 <= 4 L sum_i(mu+nu_i/2).

Any two different leaves have a first differing bit, so their cross forms vanish by the constraint at that node. Their E_i action is unchanged. Combining (4) and c2 gives c1+c2 <= 4 L s(s mu+sum nu_i), exactly (1). The main benefit of the one-shot construction is that no successive compression error enters the original first- or second-derivative budgets.

If pi is the M-orthogonal projection onto Z, direct expansion gives
    (A'_x)^2+A'_x = pi F_x|Z + pi A_x (I-pi) A_x|Z.
The last term factors through a c-dimensional complement. This proves the additional mean defect estimate. The alternating property is preserved by restriction.

## 6. Extract many useful leaves from rank profiles (not only worst-case directions)

Assume the h_i are independent. Let w_alpha=dim Z_alpha, n'=n-c, and delta(h)=|n-2 rank E_h|. For nonzero t in F_2^s put h(t)=sum t_i h_i. E_h preserves Z and Z^perp and is scalar with eigenvalue t dot alpha on Z_alpha. Therefore

    |sum_alpha w_alpha (-1)^(t dot alpha)|
        = |n'-2 rank(E_h|Z)| <= delta(h(t))+c.

Here rank on Z^perp is between 0 and c, so the error is at most c, not 2c. Walsh orthogonality gives L sum w_alpha^2 as the sum of squared Fourier coefficients; Cauchy-Schwarz then gives, if n'>0,

    #nonzero leaves >= L n'^2 /
        (n'^2 + sum_(t != 0)(delta(h(t))+c)^2).                    (6)

In particular, a balanced-rank direction family yields many independent common isotropic vectors, one per leaf, even if the original parameter dimension is very large. If h_i are chosen from a parameter subspace H0 of dimension >=s, put nu_bar=average_(h!=0 in H0) rank(E_h^2+E_h) and tau^2=average_(h!=0 in H0) delta(h)^2. A uniformly random ordered independent s-tuple in H0 has each h_i and every nonzero combination h(t) uniform on H0 minus zero (GL(H0) symmetry). Thus expected sum nu_i=s nu_bar, expected sum delta(h(t))^2=(L-1) tau^2. Normalize the two nonnegative sums by these expectations, omitting any identically zero denominator. Some tuple has their sum <=2, hence simultaneously each sum is <=2 times its expectation. For that tuple (1) yields

    c <= C = 4 L s^2 (mu+2 nu_bar),

and Minkowski/Cauchy-Schwarz gives sum_(t!=0)(delta(h(t))+c)^2 <=(L-1)(sqrt(2) tau+c)^2. Formula (6) now uses only average direction defect and RMS rank imbalance on H0. If C<n, the denominator with c replaced by C and numerator with n' replaced by n-C supplies a valid (weaker) bound (the ratio is monotone in these changes).

For instance choose s=floor(log2 sqrt(n)), L between sqrt(n)/2 and sqrt(n). If mu+nu_bar=O(n^(1/4)/(log n)^2) and tau=O(n^(3/4)), then C=O(n^(3/4))=o(n), and (6) gives Omega(sqrt(n)) common isotropic dimension, with constants depending only on the stated O constants. This gives a graph-scale clique on the full ambient vertex space in the earlier feature-map setting whenever these operators are precisely the scalar forms whose annihilation reduces to graph-triangle parity. It does not give an analogous claim for arbitrary sparse vertex subsets. Neither the mean direction-defect hypothesis nor the rank-balance hypothesis follows from mu alone. An exact affine family of noncommuting projections can have directions with large idempotence defect; that is the tilted regime which remains to be addressed.

## 7. Verification and boundaries

Deterministic exact GF(2) executable audit and stdout: 0d207c764de961f0921b5ef25f4cb5dbd6123afd and 746961611ecea82b71e1e3e86dda4a56216680fd. Two initial executions agreed: 350 standalone rectangular families; 382 compression steps; 3,708 rank-drop inequalities; 240 full affine operator families; 479 exact spectral roundings; 801 commutator budgets; 240 normal-form invariant spans; 3,460 exact-leaf direction checks; 28,326 final cross checks; 240 codimension inequalities; 884 Walsh discrepancy checks; 66 nontrivial proper compressions and 104 zero-defect examples. These are finite diagnostics, not a kernel proof of the universal theorem. The proof uses standard Fitting decomposition, elementary rank inequalities, symplectic complements and finite Walsh orthogonality; related rank-metric stability work includes Elek--Grabowski DOI 10.4171/GGD/623 (complex matrices, not a direct invocation here). No originality claim.

Pinned helper candidate formalizes the invariant-step mechanism, the one-step projection split, the self-adjoint error argument, and exact compression/budget identities. Local Lean/lake unavailable; no official stock root checker. Original hosted run 47511497103 reconfirmed completed success. Prior selector Parseval run 48268683388 queued. Public root remained open at inspection on 2026-12-09 UTC, but the site activity now shows @NickPlaysCrypto sent a proof; no accepted result is shown. Check its actual verdict before any new root submission. Brave lacks originating browser context. W72 receipt URLs failed fresh retrieval; do not duplicate 36121 or 36124. W99 H1-H4 solved-elsewhere exclusions 1426878,1427141,1427223,1427281 and historical signed H1 36645 preserved. W120 untouched.

Next step: bound or exploit mean direction defect on a rank-balanced parameter subspace. If it remains large despite small mu, use the identity [P,E_h] approximately E_h^2+E_h to pursue a tilted analogue of simultaneous purification rather than assuming selectors exist. This is an independent handoff, not READY_FOR_PUBLISH.
