# Anticommuting solutions of the coupled normal equations

Let \(E\) be a finite-dimensional real inner-product space. Write \(C(x,y)=C_xy\) for the product of a real symmetric cubic tensor, so \(C_x\) is self-adjoint. Assume its radical \(\bigcap_x \ker C_x\) is zero. Equivalently, the values \(C(x,y)\) span \(E\). For a second symmetric cubic \(D\) and a linear map \(M\), put \(F=C(x,x)\) and \(G=D(x,x)\). The normal equations studied here are

\[
5\langle MF,F\rangle-4\langle C_x Mx,F\rangle=0
\]
and
\[
C_x G-2D_xF+2 C_x^2 Mx+5C_xMF-2C_{Mx}F=0.
\]

## The classification

Suppose \(C_xM=-MC_x\) for every \(x\). Then \(M\) is skew-adjoint, and the equations have the unique symmetric-cubic solution
\[
D(x,y)=-\frac13 M C(x,y).
\]
On an orthogonally indecomposable full-support cubic, the space of such maps \(M\) has dimension zero or one. Its dimension is one exactly when the cubic is the real part of a complex symmetric trilinear form for an orthogonal complex structure. For an arbitrary orthogonal decomposition into indecomposable cubic factors, the dimension equals the number of factors with this property. In particular it is at most \(\lfloor \dim_{\mathbb R} E/2\rfloor\). This classifies maps satisfying the stated anticommutation condition. The classification of all solutions of the two normal equations remains open in general.

## Proof

Input symmetry gives \(C_{Mx}=-MC_x\). Because \(C_{Mx}\) is self-adjoint, \(MC_x=C_xM^*\). Anticommutation now gives \(C_x(M+M^*)=0\) for every \(x\). The radical hypothesis implies \(M^*=-M\). Also \((x,y)\mapsto MC(x,y)\) has symmetric inputs and self-adjoint multiplication operators, so the displayed \(D\) is a symmetric cubic.

The scalar equation vanishes since \(C_xMx=-MF\) and \(\langle MF,F\rangle=0\). Write \(D=aMC\), where \(a=-1/3\). The five vector summands are scalar multiples of \(MC_xF\). In their displayed order the coefficients are \(-a,-2a,2,-5,2\). Their sum \(-3a-1\) is zero. For uniqueness, subtract two solutions with the same \(M\). Their difference \(D'\) obeys \(C_xD'(x,x)-2D'_xC(x,x)=0\). The zero-normal elimination theorem for full-support cubics implies \(D'=0\).

The self-adjoint operator \(M^2\) commutes with every \(C_x\). Whenever a self-adjoint operator \(A\) commutes with every \(C_x\), its eigenspaces give orthogonal cubic factors. Indeed, \(AC(x,y)=C(Ax,y)=C(x,Ay)\), so products between distinct eigenspaces vanish, and the product of two vectors in one eigenspace stays there. On an indecomposable factor, \(M^2\) is therefore scalar. If \(M\ne0\), skew-adjointness implies \(M^2=-\omega^2 I\) for some \(\omega>0\), and \(J=M/\omega\) is an orthogonal complex structure.

Write \(T(x,y,z)=\langle C(x,y),z\rangle\). The equality \(C(Jx,y)=-JC(x,y)\) yields \(T(Jx,y,z)=T(x,Jy,z)=T(x,y,Jz)\). Then
\[
H(x,y,z)=T(x,y,z)-iT(Jx,y,z)
\]
is symmetric and complex-linear in every argument for multiplication by \(J\). Conversely, the real part of any such complex trilinear form has \(C(Jx,y)=-J C(x,y)\), by symmetry, complex multilinearity and skew-adjointness of \(J\).

Suppose \(N\) is another anticommuting map. Computing \(C(Mx,Ny)\) with each input in turn gives \(MN C(x,y)=NM C(x,y)\). The products span \(E\), hence \(MN=NM\). Thus \(MN\) is self-adjoint and commutes with every \(C_x\). On an indecomposable factor \(MN\) is scalar. If \(M\ne0\), it is invertible there, so \(N\) is a scalar multiple of \(M\).

Finally, in an arbitrary orthogonal direct sum of indecomposable cubic factors, each factor has zero radical because the ambient tensor does. If \(x\) lies in one factor and \(y\) in another, \(C(Mx,y)=-M C(x,y)=0\). Varying \(y\) shows that \(Mx\) has no component in the other factor. Thus all anticommuting maps act factorwise. The complex structures of distinct eligible factors, extended by zero, are independent and span the entire space of anticommuting maps.

## A two-dimensional solution

On \(\mathbb R^2\) with its usual metric, use the cubic \(\operatorname{Re}(z^3)\), normalized by
\[
C((x,y),(s,t))=(xs-yt,-xt-ys).
\]
The radical is zero, as \(C_{(1,0)}=\operatorname{diag}(1,-1)\). For \(M(x,y)=(-y,x)\), one has \(C_xM=-MC_x\), and the unique allowed symmetric cubic satisfies
\[
D((x,y),(x,y))=(-2xy,-x^2+y^2)/3.
\]
This gives a nonzero skew solution. Taking orthogonal sums of these planes attains the dimension bound in every even real dimension. Adding a one-dimensional active real cubic attains the bound in odd dimension as well.

The argument uses the coupled equations derived in the W100 midpoint work and the earlier full-support zero-normal elimination. The classification follows from tensor symmetry and the real self-adjoint spectral theorem. Kernel formalization of these statements is pending.
