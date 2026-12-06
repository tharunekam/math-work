# A negative-type criterion for midpoint updates with an interacting exterior

Let \(a,b=a+1,c=a+2\) be a fresh consecutive triple. All weights incident to \(a,b,c\), including those between the three sites, are the natural path distances. Allow an arbitrary symmetric, entrywise nonnegative exterior matrix \(B\). Write \(w_e=|e-b|\), \(v_e=\operatorname{sgn}(e-b)\). Suppose
\[
     h^TBh\le0\quad\text{whenever } h^Tw=h^Tv=0 .
\]
This hypothesis permits interactions among the exterior modifications. For \(0\le s\le1/2\), increasing both orientations of \(ab,bc\) by \(s\) and decreasing both orientations of \(ac\) by \(2s\) raises the permanent by at least
\[
                   4s(1-s-s^2)\operatorname{per}(B).
\]

Use the notation \(Z=\det(I-XB)^{-1}\) and \(S=wv^T-vw^T\), with \(H=\det(I-XB)\) and \(H_+=\det(I-X(B+S))\). Exterior path elimination and the direct three-site permanent expansion give the exact gain \(4s[x_E]Z(Z H_+-s-s^2)\). The details appear in disjoint-midpoint-updates.md (ff5988bc1a73f4079a094fa7d2d4c88a2f98a719); the gain formula itself uses only natural incidence of the fresh triple.

For each subset \(T\) of exterior sites with \(k=|T|\ge2\), take restrictions \(w_T,v_T\). If they are dependent then the \(x_T\) coefficient of \(H_+-H\) vanishes. Otherwise take an orthonormal basis whose first two vectors span them. The rank-two skew perturbation in the first two coordinates has off-diagonal entries \(\pm\gamma\), with \(\gamma^2=\|w_T\|^2\|v_T\|^2-(w_T^Tv_T)^2\). In \(\det(B_T+uS_T)\) the linear term vanishes by transposition, and the quadratic term is \(\gamma^2\det(B_T|_{W_T})\), where \(W_T=\{w_T,v_T\}^\perp\) and the restriction means orthogonal compression. Thus
\[
 [x_T](H_+-H)=\gamma^2\det(-B_T|_{W_T})\ge0.
\]
The compression is negative semidefinite by zero extension of vectors from \(T\). Degree zero and one vanish. Hence \(Z H_+=1+Z(H_+-H)\) is coefficientwise at least 1 in the squarefree quotient, since the squarefree coefficients of \(Z\) are permanents of nonnegative principal submatrices. Extracting \(x_E\) proves the claim.

A sufficient hypothesis is that adjoining the midpoint with the row \(w^T\) and zero diagonal gives a symmetric matrix with at most one positive eigenvalue. In that matrix \(e_b\) is isotropic and its orthogonal space for the associated bilinear form is nonpositive, unless \(e_b\) belongs to the radical. When \(w\ne0\), it cannot belong to the radical. Concretely, if \(h\perp w\) had \(h^TBh>0\), the constant-coordinate vector \(e_b\) is orthogonal to \((0,h)\). Its orthogonal complement to \((0,h)\) contains some \(z\) with \(\langle e_b,z\rangle\ne0\), obtained by subtracting a multiple of \((0,h)\) from any vector pairing nontrivially with \(e_b\). The two-plane spanned by \(e_b,z\) has a negative determinant and one positive direction, yielding a second positive direction orthogonal to \((0,h)\), a contradiction. The case of empty exterior is immediate.

In particular the criterion applies when the augmented matrix is of conditional negative type on the Euclidean zero-sum hyperplane. Conditional negative type along the homogeneous 1–2 interpolation alone does not restore natural incidence to a triple already touched by that interpolation.
