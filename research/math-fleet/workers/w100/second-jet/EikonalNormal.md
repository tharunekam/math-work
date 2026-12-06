# The coupled normal equations for eikonal cubic tensors

Let \(E\) be a finite-dimensional real inner-product space. A symmetric cubic tensor is represented by a product \(C(x,y)=C_xy\) such that \(T(x,y,z)=\langle C(x,y),z\rangle\) is symmetric in all three arguments. Set \(F(x)=C(x,x)\). Assume the eikonal identity
\[
\|F(x)\|=\lambda\|x\|^2 \qquad(\lambda>0).
\]
For a linear map \(M:E\to E\) and another symmetric cubic \(D\), let \(G(x)=D(x,x)\). The scalar and active components of the W100 coupled normal equations are
\[
5\langle MF,F\rangle=4\langle C_xMx,F\rangle,\tag{1}
\]
\[
C_xG-2D_xF+2C_x^2Mx+5C_xMF-2C_{Mx}F=0.\tag{2}
\]
Every displayed polynomial identity is required for all \(x\in E\).

**The scalar equation forces \(M^*=-M\). The complete solution space to (1) and (2) has real dimension one if \(\dim E=2\), and dimension zero in every other dimension.** In the plane, \(C\) is a rotated and scaled conjugate-square product and the solutions are precisely \(M=tJ,\ D=-MC/3\), where \(J\) is rotation by a right angle.

The proof normalizes \(\lambda=1\) by replacing \(C,D\) by \(C/\lambda,D/\lambda\). Every term of either equation is then divided by \(\lambda^2\).

## The scalar equation

Differentiate the identity \(\|F(x)\|^2=\|x\|^4\) in an arbitrary direction and use cubic symmetry. A second differentiation of the resulting vector identity gives
\[
C_xF(x)=\|x\|^2x,\qquad C_{F(x)}+2C_x^2=\|x\|^2 I+2x\otimes x.\tag{3}
\]
For unit \(x\), the vector \(F(x)\) is a unit vector. Write \(q(x)=\langle Mx,x\rangle\). Combining (1) and (3) gives
\[
5q(F(x))=4q(x).
\]

If \(E\ne0\), choose a unit \(y\) maximizing \(|q|\). If \(F(y)=-y\), evenness of \(q\) gives \(q(y)=0\). Otherwise \(C_y\) swaps \(y\) and \(F(y)\), so it fixes the nonzero sum \(w=y+F(y)\). Put \(x=w/\|w\|\). Cubic symmetry gives \(\langle F(x),y\rangle=\langle C_yx,x\rangle=1\), hence \(F(x)=y\). Consequently \(|q(y)|\le4|q(y)|/5\), so again \(q(y)=0\). Polarizing \(q=0\) proves skew-adjointness. The assertion for \(E=0\) follows directly.

## The active equation at an idempotent

Contract (2) with \(x\). The two \(D\)-terms combine to \(-\langle F,G\rangle\), the first and last remaining terms cancel by cubic symmetry, and the other term is \(5\langle MF,F\rangle\). Skew-adjointness thus gives \(\langle F,G\rangle=0\). Differentiating in a free direction yields
\[
C_xG+D_xF=0.
\]
Because \(C_{Mx}F=C_FMx\), the second identity of (3) and \(\langle Mx,x\rangle=0\) reduce (2), for unit \(x\), to
\[
3C_xG+(6C_x^2-2I)Mx+5C_xMF=0.\tag{4}
\]

Take a positive unit idempotent \(e\), meaning \(F(e)=e\), and put \(L=C_e\). The operator \(L\) fixes \(e\). On \(e^\perp\), (3) gives \(L+2L^2=I\), so its eigenvalues are \(1/2\) and \(-1\). Both \(G(e)\) and \(Me\) are perpendicular to \(e\). The two corresponding components of (4) satisfy
\[
G(e)_{1/2}=-\tfrac43(Me)_{1/2},\qquad
G(e)_{-1}=-\tfrac13(Me)_{-1}.\tag{5}
\]

Every vector in the \(1/2\)-eigenspace is tangent to a curve of positive unit idempotents. To see this, take a unit eigenvector \(u\). The quadratic coefficient of \(C_{e+tu}F(e+tu)=\|e+tu\|^2(e+tu)\) gives \((L+I)F(u)=e\). As \(\|F(u)\|=1\), write
\[
F(u)=\tfrac12e+\tfrac{\sqrt3}{2}v,\qquad Lv=-v,\quad\|v\|=1.
\]
Here \(e,u,v\) are orthonormal. Since \(\langle F(v),e\rangle=\langle Lv,v\rangle=-1\), equality of norms gives \(F(v)=-e\). The equality \(C_uF(u)=u\) gives \(C(u,v)=\sqrt3\,u/2\). The vector
\[
\gamma(t)=a e+b u+c v,\quad
a=(1+3\cos t)/4,\quad b=(\sqrt3/2)\sin t,\quad c=\sqrt3(1-\cos t)/4
\]
has \(F(\gamma)=\gamma\) by these product identities. Indeed its components after applying \(F\) are \(a^2+b^2/2-c^2\), \((a+\sqrt3c)b\), and \(\sqrt3b^2/2-2ac\), which equal \(a,b,c\). It has unit norm and derivative \(\sqrt3\,u/2\) at zero.

The cubic function \(h(x)=\langle G(x),x\rangle\) vanishes on every positive unit idempotent, since \(\langle G,F\rangle=0\). Its derivative in direction \(u\) at \(e\) is \(3\langle G(e),u\rangle\). Thus \(G(e)_{1/2}=0\), and (5) yields
\[
G(e)=-Me/3.\tag{6}
\]

## Three idempotents determine a quadratic on each generated plane

Let \(H(x)=G(x)+MF(x)/3\). This is a homogeneous quadratic map and (6) says that \(H(e)=0\) on all positive unit idempotents. We show that it vanishes everywhere.

For unit \(x\) with \(F(x)=\pm x\), one of \(x,-x\) is a positive unit idempotent, so \(H(x)=0\). Otherwise put \(f=\langle F(x),x\rangle\), \(g=\sqrt{1-f^2}>0\), \(v=(F(x)-fx)/g\). The vectors \(x,v\) are orthonormal. Equation (3) gives
\[
C(x,v)=gx-fv,\qquad F(F(x))=2fx-F(x).
\]
For the latter identity apply the operator identity in (3) to \(F(x)\), using \(C_xF(x)=x\). Expanding \(F(fx+gv)\) now gives \(F(v)=-F(x)\). Thus the generated plane is closed under the product. Identify \(x\) with \(1\) and \(v\) with \(i\). On this plane
\[
F(z)=(f+ig)\overline z^{\,2}.
\]
Its three positive unit idempotents are the three distinct cube roots of \(f+ig\), on three distinct real lines. Each component of a homogeneous quadratic polynomial on a real plane vanishing on three distinct lines is identically zero. Hence \(H\) vanishes on the entire plane, including \(x\). Homogeneity covers arbitrary vectors.

Polarization now gives \(D(x,y)=-MC(x,y)/3\). Since \(D_x\) is self-adjoint and \(M^*=-M\), this identity implies \(C_xM=-MC_x\) for every \(x\). Conversely, the anticommutation and full symmetry imply \(M^*=-M\) because the eikonal cubic has zero radical. With \(D=-MC/3\), the five terms of (2) have coefficients \(1/3,2/3,2,-5,2\) multiplying \(MC_xF\), and (1) vanishes by skew-adjointness. The anticommuting sector therefore accounts for the entire joint kernel.

## The dimension bound

An eikonal cubic admits no nontrivial orthogonal product decomposition. For nonzero vectors \(u,v\) in different factors one would have \(\|F(u+v)\|^2=\|u\|^4+\|v\|^4\), whereas \(\|u+v\|^4\) has the additional term \(2\|u\|^2\|v\|^2\).

For an anticommuting \(M\), the self-adjoint map \(M^2\) commutes with every \(C_x\). Its eigenspaces would yield orthogonal product factors, because \(M^2C(u,v)=C(M^2u,v)=C(u,M^2v)\). If \(M\ne0\), indecomposability and skew-adjointness thus imply \(M^2=-\omega^2 I\) for some \(\omega>0\). Then \(J=M/\omega\) makes \(E\) a Hermitian space \(\mathbb C^m\), and \(C(Ju,v)=-JC(u,v)\) makes \(F(z)\) antiholomorphic quadratic.

Conjugate the outputs in orthonormal complex coordinates. There is a complex linear map \(A:\mathbb C^{m(m+1)/2}\to\mathbb C^m\) with \(\overline{F(z)}=A V(z)\), where \(V\) lists \(z_i^2\) and \(\sqrt2 z_i z_j\) for \(i<j\). The eikonal equality and \(\|V(z)\|^2=\|z\|^4\) give \(V(z)^*(A^*A-I)V(z)=0\). The monomials \(z^\alpha\bar z^\beta\) are linearly independent as polynomials on real and imaginary coordinates, since the change from those coordinates to \(z,\bar z\) is complex invertible. Coefficient comparison yields \(A^*A=I\). Thus \(m(m+1)/2\le m\), forcing \(m\le1\).

In real dimension two there is some \(x\) with \(F(x)\notin\mathbb R x\). Otherwise \(F(x)=s(x)x\) on the unit circle, where \(s\) is continuous with values \(\pm1\), and evenness of \(F\) forces \(s(-x)=-s(x)\), contrary to connectedness. The generated conjugate-square plane is therefore the whole space. Its ordinary complex structure \(J\) anticommutes with every \(C_x\), and every planar skew-adjoint endomorphism is a multiple of \(J\). This gives the claimed single degree of freedom and finishes the classification.

The argument is a pointwise result about the stated coupled normal equations. The complete classification above is a mathematical proof. The accompanying Lean source covers the normalized scalar implication and awaits kernel verification. The coupled classification has not been formalized in Lean.
