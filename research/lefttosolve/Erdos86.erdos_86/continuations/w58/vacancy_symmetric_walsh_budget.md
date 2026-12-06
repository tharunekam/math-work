# A symmetric Walsh budget for vacancy, directional rows and root degrees

This note concerns the **actual** edge indicators of an arbitrary cube graph; square-freeness is needed only for the signed-square specialization and the extremal conclusion below. It gives a spectral restriction on a putative positive-vacancy extremizer, not a proof that such an extremizer exists or is impossible.

Use the uniform vertex and direction measures on \(Q_n\), \(n\ge2\). Put \(f_i(x)\in\{0,1\}\) for the retained edge, \(E_{ij}(x)\in\{0,1\}\) for an empty \(ij\)-square and \(E_{ii}=0\). Write
\[
 y_i=n^{-1}\sum_j E_{ij},\quad z=n^{-1}\sum_i y_i,\quad d=n^{-1}\sum_i f_i,\quad
 p_i=\mathbb E f_i,\quad m_i=\mathbb E y_i,\quad q_{ij}=\mathbb E E_{ij}.
\]
The mean \(v_0=\mathbb Ez\) equals \((1-1/n)v\) in terms of geometric vacancy. All Walsh coefficients use uniform probability normalization.

## Exact least-energy pair table

For a support \(S\subseteq[n]\) put \(J=[n]\setminus S\), \(m=|J|\), \(b=m/n\), and set
\[
 A_{ij}=\widehat E_{ij}(S),\quad Y_S=n^{-1}\sum_i\widehat y_i(S)^2,\quad Z_S=\widehat z(S)^2,\quad B_S=n^{-2}\sum_{ij}A_{ij}^2.
\]
The square flag ignores both own bits: \(A\) is symmetric, zero on the diagonal, and supported on \(J\times J\). For \(m\ge3\) there is the **exact** nonnegative residual identity
\[
 B_S=\frac{2n}{m-2}\left(Y_S-\frac{Z_S}{b}\right)
       +\frac{n^2}{m(m-1)}Z_S+\frac1{n^2}\sum_{ij}(A_{ij}-P_{ij})^2,       \tag{1}
\]
where \(r_i=\sum_jA_{ij}=n\widehat y_i(S)\), \(R=\sum_i r_i=n^2\widehat z(S)\) and
\[
 P_{ij}=\frac{r_i+r_j}{m-2}-\frac{R}{(m-1)(m-2)}\quad(i,j\in J,\ i\ne j),
\]
with all other entries zero. Indeed the row sums of \(P\) are \(r_i\), and \(P_{ij}=\alpha_i+\alpha_j\) on distinct indices in \(J\). Consequently \(\sum_{ij}P_{ij}(A_{ij}-P_{ij})=2\sum_i\alpha_i\sum_j(A_{ij}-P_{ij})=0\). Its squared norm is \(2\sum_i\alpha_i r_i=2\sum_i r_i^2/(m-2)-R^2/[(m-1)(m-2)]\). Dividing by \(n^2\) and splitting into the constant and centered row-sum vectors gives (1). In particular this is the sharp linear-algebraic bound among symmetric zero-diagonal matrices with prescribed row sums; no assertion that every minimizer is a cube flag is made. If \(m=2\), the two row sums agree and \(B_S=n^2 Z_S/2\); if \(m<2\), all vacancy coefficients vanish. All cases satisfy
\[
 Y_S\le \frac{(m-1)_+}{n} B_S,\qquad B_S\ge 2Y_S/b-Z_S/b^2\quad(b>0).            \tag{2}
\]
The first is row-wise Cauchy. The second also follows by allowing diagonal entries and projecting onto symmetric matrices of the form \(\alpha_i+\alpha_j\); or directly from (1), since \(Y_S-Z_S/b\ge0\).

The available nonconstant pair energy is exactly
\[
 B=\sum_{S\ne\varnothing}B_S=v_0-\frac1{n^2}\sum_{ij}q_{ij}^2
 \le v_0(1-v_0).                                                        \tag{3}
\]
In particular for every \(0<\gamma\le1\) the total directional vacancy energy on \(|S|>(1-\gamma)n\) is at most \(\gamma B\). Unlike a mere bound on the Fourier degree of one row this uses the actual omitted partner directions.

## A symmetric dual covariance bound

Define \(F_S=n^{-1}\sum_i\widehat f_i(S)^2\), \(D_S=\widehat d(S)^2\), \(U=\sum_{S\ne\varnothing}F_S=\mathbb E_i p_i(1-p_i)\) and \(M=\mathbb E_i p_i m_i\). Pointwise \(f_i y_i=0\). Parseval thus gives the **negative** covariance
\[
 \sum_{S\ne\varnothing}n^{-1}\sum_i\widehat f_i(S)\widehat y_i(S)=-M .
\]
For each support the left summand also equals \(n^{-2}\sum_{ij} A_{ij}(\widehat f_i(S)+\widehat f_j(S))/2\), by symmetry. Its second factor has exactly the squared norm
\[
 \frac1{n^2}\sum_{\substack{i,j\in J\\ i\ne j}}
 \left(\frac{\widehat f_i(S)+\widehat f_j(S)}2\right)^2
 =\frac{m-2}{2n}F_S+\frac12 D_S .
\]
This identity includes \(m=1\) (the two terms cancel) and \(m=0\) (both vanish). Applying Cauchy to all nonconstant supports and ordered pairs proves
\[
 M^2\le\frac{B}{2}\left[(1-2/n)U-L+\operatorname{Var}d\right],
 \qquad L=\sum_{S\ne\varnothing}\frac{|S|}{n}F_S.                        \tag{4}
\]
Thus directional heterogeneity of the mean vacancy table costs exactly its squared mass in the budget \(B\), rather than being discarded.

There is a direct physical interpretation of \(L\). Let \(P=\mathbb E_{x,i,j} f_i(x)f_i(x^j)\), with iid directions including repeats. A flip on a support bit changes the corresponding Walsh sign, so \(L=(p-P)/2\) where \(p=\mathbb E_i p_i\). For a square-free graph, if \(o\) is the fraction of exactly opposite-two squares and \(r\) the fraction of three-edge squares, then \(P=p/n+(1-1/n)(o+r)/2\). Also \(4\operatorname{Var}d=(1+(n-1)(v-o))/n-(2p-1)^2\), by the signed-degree identity. Substituting gives a constraint on the ordinary face histogram and the squared directional means without any assumption of vertex or row symmetry.

A useful nonsymmetric simplification is
\[
 M^2\le B\sum_{S\ne\varnothing}\frac{(m-1)_+}{n}F_S ,                   \tag{5}
\]
by \(D_S\le bF_S\). If a density-extremizing sequence makes the sum in (5) vanish, its vacancy vanishes: the row-density concentration in rooted_row_density_laws.md gives \(M=pv_0+o(1)\) and \(p\to p_*\ge1/2\). This is a sufficient conditional sparse-witness criterion, not an unconditional assertion of concentration at these high Fourier levels.

## When the total rooted vacancy is nearly flat

Write \(Y=\sum_{S\ne\varnothing}Y_S\), \(Z=\sum_{S\ne\varnothing}Z_S=\operatorname{Var}z\). On \(b\ge\gamma\), (2) implies \(2Y_S\le B_S+\gamma^{-2}Z_S\). On \(b<\gamma\), the first part of (2) bounds the remaining sum of \(Y_S\) by \(\gamma B\). Hence for every \(0<\gamma\le1\),
\[
 2Y\le (1+2\gamma)B+\gamma^{-2}Z.
\]
Jensen gives \(Z\le B\), so optimizing at \(\gamma=(Z/B)^{1/3}\) if \(B,Z>0\), with the limiting zero cases understood, yields
\[
 2Y\le B+3(B^2Z)^{1/3},\qquad
 2M^2\le U\,[B+3(B^2Z)^{1/3}].                                       \tag{6}
\]
The second bound uses the row covariance and Cauchy. Thus when \(B>0\), \(U>0\), the actual rooted vacancy has variance at least \([2M^2/U-B]_+^3/(27B^2)\). On an extremizing sequence with \(p_i\to p_*\) in mean square and \(v_0\to v\), \(M\to p_*v\) and \(U\to p_*(1-p_*)\). If \(Z\to0\), (6) forces
\[
 \limsup\frac1{n^2}\sum_{ij}(q_{ij}-v_0)^2
 \le v(1-v)-\frac{2p_*v^2}{1-p_*}.                                    \tag{7}
\]
This controls simultaneous directional-table heterogeneity and spatial flatness at density \(p_*\). It is not by itself a zero-vacancy bound.

## A joint private spectral band is necessary at positive vacancy

Take any ordinary near-maximizing sequence of growing dimensions with \(v_0\to v>0\). The known low-level estimate in rooted_row_density_laws.md gives \(\sum_{0<|S|\le d_n}F_S=o(1)\) for every sublinear \(d_n\). Since \(Y\le B\le1\), the contribution of these modes to the signed covariance tends to zero. On \(|S|>(1-\gamma)n\), (2) bounds the absolute covariance by \(\sqrt{\gamma B U}\). Therefore for every fixed \(\gamma\in(0,1)\), the *same* intermediate band carries
\[
 \liminf\left|\sum_{d_n<|S|\le(1-\gamma)n}\frac1n
                   \sum_i\widehat f_i(S)\widehat y_i(S)\right|
 \ge p_*v-\sqrt{\gamma\,p_*(1-p_*)v(1-v)} .                            \tag{8}
\]
In particular this is positive if \(\gamma<p_*v/[(1-p_*)(1-v)]\). The bound on the right is on joint edge/vacancy covariance, not merely on the existence of separate medium-degree coefficients. It applies also at the least possible extremal vacancy. A proof of the absence of this joint medium-support covariance along some cofinal near-maximizing sequence would suffice for the sparse-witness obligation. Current low-frequency and common-sketch restrictions do not exclude it.

## Verification scope

The companion deterministic replay computes the literal edge and empty-face flags, the exact integer Walsh transforms, the zero-diagonal projection and residual, all covariance and dual-norm identities, rational root-variance bounds, and the physical signed-degree identities. It exhausts *all* labeled graphs through Q3 (including the 2,902 square-free masks), tests deterministic samples in Q4–Q6, the existing 55-edge square-free Q5 witness, and independent symmetric integer matrices. The written spectral proof and finite replay are separate from Lean kernel verification. No new Lean theorem or unrestricted root certificate is asserted here.
