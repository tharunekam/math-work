# Alternating-square mass, outgoing-degree moments and a stationary restriction

Normalize the positive threshold to \(t=1\). For an A row write \(U_i\) for outgoing mass, \(r_i=(1-U_i)_+\) and \(e_i=(U_i-1)_+\). Use
\[
 Z_A=\sum_i p_i r_i,\quad E_A=\sum_i p_i e_i,\quad
 D_A=\sum_i p_i r_i^2,\quad X_A=\sum_i p_i e_i^2 .
\]
Use the symmetric notation on B, with outgoing masses \(V_b\), and write \(Z=Z_A+Z_B,D=D_A+D_B\). Let \(Q\) be the sum of the products of the four vertex masses over all alternating directed squares. The cover \(M\) can contain either path type.

## A pair of moment bounds, valid without stationarity

Put \(W=\sum_b p_bV_b(A-V_b)\). If \(w_{ij}\) is the mass of B vertices through which \(i\to b\to j\), then \(w_{ij}-w_{ji}=U_i-U_j\) and
\[
 Q=\tfrac12\sum_{i,j}p_i p_j w_{ij}w_{ji},\qquad
 \sum_{i,j}p_i p_j(w_{ij}+w_{ji})=2W .
\]
Weighted Cauchy applied to \((w_{ij}+w_{ji})^2\), followed by the weighted pair-variance identity for \(U_i-U_j\), proves
\[
 Q\ge {W^2\over2A^2}
       -{A(D_A+X_A)-(Z_A-E_A)^2\over4}\quad(A>0).
\tag{1}
\]
Independently,
\[
 W\ge A(1-Z_B)-Z_A+E_A .
\tag{2}
\]
Indeed \(W=(A-1)\sum p_bV_b+\sum p_bV_b(1-V_b)\).
Using \(\sum_i p_iU_i+\sum_b p_bV_b=AB\) and
\(\sum_i p_i U_i=A-Z_A+E_A\) gives
\((A-1)\sum_b p_bV_b=A(1-Z_B)-Z_A+E_A+A E_B\).
Each \(V_b\le A\), so \(A E_B+\sum_b p_bV_b(1-V_b)\ge0\) termwise.
For any individual selected face, its completing mass is the total weight of vertices completing it to an alternating square. If all selected completing masses are at most \(c\), summing their square incidence weights gives \(Q\le c M\).

## Consequence at a stationary violation of coefficient eight

At any interior minimizing violation, \(S=3D+8M=2Z<1\) and both part masses exceed one. Suppose that for one part \(1<A\le2\), that \(X_A\le 2E_A/A^2\), and that every selected face has completing mass at most one. Then (2) has positive right-hand side and
\[
 {W\over A}\ \ge\ 1-Z+(1-1/A)Z_A+E_A/A .
\]
Apply (1) together with \(M\ge Q\). Since \(1-Z>1/2\),
\[
 S\ge 4(1-Z)^2+4(1-1/A)Z_A+4E_A/A+
      (3-2A)D_A+3D_B-2A X_A+2(Z_A-E_A)^2 .
\]
The two terms in \(E_A,X_A\) sum to a nonnegative number. Also \(D_A\le Z_A\), and \(4(1-1/A)\ge\max(2A-3,0)\) for \(1\le A\le2\): multiplying the nontrivial comparison by \(A\) gives \(7A-4-2A^2\ge0\) on this interval. Thus \(S\ge4(1-Z)^2>1\), a contradiction.

In particular a stationary violation has a vertex of outgoing mass strictly greater than one. Otherwise \(E_A=E_B=X_A=X_B=0\), every selected face has completing mass at most its sink's outgoing mass (at most one), and choosing the smaller part gives \(1<A\le2\) since \((A-1)(B-1)=1-Z\le1\). More generally in the displayed sufficient condition the cap \(U_i\le3/2\) on the chosen side ensures \(X_A\le E_A/2\le2E_A/A^2\); the opposite side may have larger outgoing masses. The completing-mass bound is still required. A cone of initial weights constrained by an outgoing cap can lose that cap under radial minimization, so this is a stationary restriction.

The standalone verifier checks the integer homogeneous form of (1), (2), and the exact alternating-square formula on 28,644 choices of orientation, integral weights and threshold with at most three vertices in each part. The mathematical bounds above apply in every finite dimension. Run node verify_square_moments.mjs.
