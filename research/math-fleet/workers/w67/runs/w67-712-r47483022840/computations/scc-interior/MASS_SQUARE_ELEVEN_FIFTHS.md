# A stationary counterexample requires a part of mass greater than 11/5

Let the normalized coefficient-eight square-cover functional and the quantities \(A,B,Z_i,D_i,T_i,W_i,J_i,Q\) be as in FOURTH_MOMENT.md and OVERFLOW_RESOURCE.md. In every finite support-minimal stationary counterexample,
\[
\max(A,B)>11/5.
\]
The excess can have arbitrary support in both parts. This result concerns the stationary reduction of the weighted block subproblem. It does not solve the registered Turán-density theorem.

## Excess pairs and cover interpolation

Write \(W_B=W_B^++W_B^0\) according as the incoming source \(a\to v\) has \(r_a>0\) or \(r_a=0\). Make the corresponding split for \(W_A\). Since inactive sources contribute zero to \(J_B\), the proof of OVERFLOW_RESOURCE.md gives \(J_B^2\le (A-1)(D_A-D_A^2/Z_A)W_B^+\). For a pair with \(e_a e_b>0\), both residuals vanish. If \(a\to b\), its contribution \(p_ap_b e_ae_b\) is at most \((B-1)p_ap_b e_b\) in \((B-1)W_B^0\); in the other direction it is at most \((A-1)p_ap_b e_a\) in \((A-1)W_A^0\). Thus
\[
 (B-1)W_B^0+(A-1)W_A^0\ge T_A T_B.
\tag{1}
\]
Every alternating directed square contains a missing path triple. For each such triple the sum of possible fourth-vertex weights is at most \(R=\max(A,B)\). Thus \(Q\le RM\). Combine \(8M=2Z-3D\) with the previous bound \(8Q\le2Z-3D+6(J_A+J_B)\) to get, for \(0\le\lambda\le1\),
\[
 8Q\le c(2Z-3D)+6\lambda(J_A+J_B),\quad c=\lambda+(1-\lambda)R.
\tag{2}
\]

## Symmetric moment estimate

Exchange the parts so \(A\ge B\) and suppose \(A\le11/5\). The analytic result BOTH_PARTS_AT_MOST_TWO.md lets us take \(A\ge2\). The identity \(T=(A-1)(B-1)-1+Z\ge0\) gives \(B\ge1+(1-Z)/(A-1)\ge17/12>7/5\). Let \(\lambda=3/4,\eta=13/10\), \(d=D/Z\in[0,2/3]\), and
\[
 L_A=1-Z+\big((A-1)Z_A+T_A+Z_B-D_B\big)/A
\]
with symmetric \(L_B\). The \(A\)-row fourth-moment lower bound gives
\[
4(L_A+W_B/A)^2+2(T_A-Z_A)^2
 \le 8Q+2A\big(D_A+(B-1)T_A-W_A\big).
\tag{3}
\]
After applying (2), move the linear \(W\) terms to the right with negative signs. The positive-source terms are absorbed by Young's inequality \(6\lambda J-bW^+\le 9\lambda^2 C/b\) for \(J^2\le CW^+\), \(b>0\). The remainder in this row contributes at most
\[
-\min\{2A/(A-1),\,8L_A/[A(B-1)]\}T_A T_B
\]
by (1). The minimum is at least \(\eta\): the first coefficient exceeds two, and the second is at least \(4/[(11/5)(6/5)]=50/33>13/10\), since \(L_A\ge1-Z\ge1/2\). The same reasoning applies to the other row.

In the mean of the two rows, the Young coefficient on \(D_A-D_A^2/Z_A\) is
\[
 \frac{9\lambda^2(A-1)}2\left(\frac{1}{2B}+\frac{A}{8L_A}\right).
\]
The side-cost bound \(3D_B\le4Z_B-2Z_A\) and \(Z_A\ge Z/3\) imply \(L_A\ge\ell(A)=1-Z+(A-1)Z/(3A)\). Since \(A\ge B\) and \(s/\ell(s)\) increases on \(s\ge1\), both Young coefficients are at most
\[
h=\frac{81}{32}(A-1)\left(\frac1{2B}+\frac{A}{8\ell(A)}\right).
\]
For monotonicity, \(\ell(s)-s\ell'(s)=1-2Z/3-2Z/(3s)>0\). The sum of the two nonnegative resource factors is at most \(Z d(1-d)\) by weighted Cauchy. The mean of \(2A D_A,2B D_B\) is at most \(AD\). The mean of the linear excess terms is at most \(B(A-1)T\), since \(B(A-1)\ge A(B-1)\).

Write \(s=T_A-T_B,\delta=Z_A-Z_B\), with \(|\delta|\le Z/3\). Completing a square gives
\[
\begin{split}
(T_A-Z_A)^2+(T_B-Z_B)^2+\eta T_A T_B
&=(T-Z)^2/2+(s-\delta)^2/2+\eta(T^2-s^2)/4\\
&\ge (T-Z)^2/2+\eta T^2/4-\eta Z^2/[18(2-\eta)].
\end{split}
\]
The last bound follows by minimizing the quadratic in \(s\). Also \(2L_A^2+2L_B^2\ge(L_A+L_B)^2\). Expanding \(L_A+L_B\) and using \(A\ge B\) gives
\[
L_A+L_B\ge K-Zd/B,\qquad K=2-[1+(1/B-1/A)/3]Z+T/A.
\]
This lower bound is positive, since \(Z\le1/2,\ d\le2/3,\ B\ge7/5,\ A\ge B\) give \(K-Zd/B\ge 2-(1+5/21)/2-5/21>0\).
Consequently a necessary scalar condition is
\[
\begin{aligned}
0\le {}&2Zc+B(A-1)T-K^2-(T-Z)^2/2-13T^2/40+13Z^2/126\\
&+ Z\{[h+(A-9)/4+2K/B]d-[h+Z/B^2]d^2\}.
\tag{4}
\end{aligned}
\]
The interval calculation always replaces \(h\) by an upper bound before writing the quadratic as separate linear and quadratic terms. This replacement increases (4), since \(d(1-d)\ge0\).

## Rational verification

The attached verifier traverses the displayed three-parameter domain \(2\le A\le11/5,\ 7/5\le B\le11/5,\ 0\le Z\le1/2\). It discards boxes incompatible with \(B\le A\) or \(T\ge0\). On each remaining box it computes rational endpoint bounds for (4) and maximizes the resulting concave quadratic exactly on \(0\le d\le2/3\), by clipping its vertex to that interval. All arithmetic is reduced signed integer fractions. The subdivision was discovered numerically; the exact replay uses just its split indices and proves all 268 leaves. Four leaves are empty. The least strict positive rational gap on the other leaves is
\[
1708866478332029328341791038254399/4124040296376463316823821038387200000 .
\]
Run `node verify_mass_square.mjs` from this directory. The result excludes (4) throughout the domain and proves the assertion. This is a native rational certificate, without a Lean checking claim.
