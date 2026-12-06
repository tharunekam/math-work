# The real midpoint kernel through seven complex dimensions

Let \(h\) be a homogeneous holomorphic cubic of full support on a Hermitian space of complex dimension at most seven. Full support means that no nonzero constant directional derivative vanishes identically. For the real cubic \(\operatorname{Re}h\), every real-linear joint normal operator is complex-linear and belongs to the skew-Hermitian trilinear centroid of \(h\). Its unique tensor partner is \(D=-LC/3\), in the conventions of the [joint kernel equations](HolomorphicJointKernel.md).

The proof for nonsingular generic Hessian and the reduction of the remaining case to the identity
\[
 h''(\bar H(w))Aw=0,\qquad H=\nabla h,
\]
are given in the [earlier reduction](HessianDegenerateHolomorphic.md). The bar here conjugates coefficients in orthonormal coordinates. It suffices to prove that the matrix \(A\) of the anti-linear component vanishes. The earlier argument covered complex dimensions through five and also treated reducible cubics. We handle the remaining irreducible forms below.

## A binary pencil with additional variables

Use an orthogonal splitting \(X\oplus Y\oplus Z\), with \(\dim X=3,\dim Y=2\), and \(s=\dim Z\in\{1,2\}\). In orthonormal coordinates put
\[
 h(x,y,z)=y^tB(x)y+D(y,z),\qquad B(x)=\sum_{i=1}^3 x_iB_i,
\]
where the symmetric \(B_i\) form a basis of all binary quadrics. This expression is valid for the original metric whenever the cubic is projectively equivalent to this form. Transport the subspace \(X\) from the projective form and let \(K=\{v:T(X,v,\cdot)=0\}\) for the third derivative \(T\). Then \(X\subset K\), and \(K\) has codimension two. Set \(Y=K^\perp\) and \(Z=K\cap X^\perp\). The three coefficient quadrics descend to the quotient by \(K\), where they are independent. Changing the complement only changes their basis and the residual cubic \(D\).

Write \(v=\bar H(w)\), \(w=(x,y,z)\). Then \(v_Y=2\bar B(x)y+\bar D_y(y,z)\) and \(v_Z=\bar D_z(y,z)\). The pair \((v_Y,v_Z)\) is dominant. Indeed the \(s\) spectator partials are linearly independent by full support. For \(s=1\) a nonzero quadratic is dominant onto the line. For \(s=2\) two independent homogeneous quadrics have nonconstant projective ratio. Their projective image is dense in the projective line, and scaling the input gives dense affine image in \(Z\). Restriction to \(y\ne0\) preserves dominance. For every such \(y\), varying \(x\) realizes every value of \(v_Y\).

The spectator block \(D_{zz}(Y,Z)\) is generically invertible. For \(s=1\), if this derivative were identically zero, the spectator derivative of \(h\) would be a binary quadratic in \(y\), a linear combination of the \(x\)-derivatives. This contradicts full support. For \(s=2\), an all-singular linear space of binary symmetric matrices has a common kernel. Indeed each nonzero member has rank one and is a scalar multiple of \(aa^t\). Members with independent \(a\)'s have an invertible linear combination. A common nonzero kernel vector \(e\) would imply \(\partial_eD\) is independent of \(z\), giving the same contradiction.

The \(X\)-row of the Hessian equation forces \((Aw)_Y=0\), since the vectors \(B_i v_Y\) span \(Y\) generically. The \(Z\)-row then reduces to \(D_{zz}(v_Y,v_Z)(Aw)_Z=0\). Dominance makes this block invertible on a dense open set of \(w\), so \((Aw)_Z=0\) identically. Write \((Aw)_X=Ex+Fy+Gz\). The \(Y\)-row now gives \(B(Ex+Fy+Gz)v_Y=0\). In degree two in \(x\) this says \(B(Ex)\bar B(x)y=0\) for every \(y\). Generic \(\bar B(x)\) is invertible, and independence of the \(B_i\) gives \(E=0\). In degree one it gives \(B(Fy+Gz)\bar B(x)y=0\). For \(y\ne0\) the last vectors span \(Y\), so \(Fy+Gz=0\) identically. This proves \(A=0\).

## Four independent ternary quadrics

Let \(V\) be a four-dimensional subspace of the complex symmetric three-by-three matrices. It contains an invertible member. Otherwise choose a rank-two member, as any all-rank-at-most-one linear space has dimension at most one. By congruence we may put its upper block in hyperbolic form with bottom row zero. For any other member write the upper symmetric block as \(U\), the last column above the diagonal as \(u\), and the last entry as \(c\). Expanding the determinant along the pencil at the chosen member first gives \(c=0\), then \(u_1u_2=0\). The image space of \(u\) is linear, so it lies on one coordinate axis. If it is zero there are at most three parameters. Otherwise interchange coordinates so \(u_2=0\). The determinant on \(V\) now equals \(-u_1^2 U_{22}\), forcing \(U_{22}=0\) identically. Again there are at most three parameters, a contradiction.

For a basis \(B_i\) of \(V\), the vectors \(B_i y\) span \(\mathbb C^3\) generically. Otherwise the Jacobian of the four quadratic coordinate functions \(y^t B_i y\) has rank at most two, so their affine image has dimension at most two in characteristic zero. The projective image closure would be a point or an irreducible curve in \(\mathbb P^3\). Independence rules out a point and any image in a plane. A line in the parameter plane on which the rational map is nonconstant has image dense in that same curve. Its restricted coordinate functions are four binary quadrics and hence linearly dependent. Its image lies in a plane, a contradiction.

For \(h(x,y)=\sum_{i=1}^4x_i y^tB_i y+D(y)\) these are exactly the two rank conditions of the [block argument](HessianDegenerateHolomorphic.md). The four-dimensional subspace of linear variables transports under projective change. Its Hermitian orthogonal complement supplies the ternary variables, and full support gives the independence of the four coefficient quadrics. The proof therefore applies to the given Hermitian metric.

## Exhaustion in dimensions six and seven

Gondim and Russo classify irreducible cubics with identically singular Hessian and full support. Their Theorem 4.3 gives the binary pencil with one spectator in projective dimension five. In projective dimension six their Theorems 4.4 and 4.7 give, respectively, the binary pencil with two spectators and the four ternary quadrics. This exhausts complex vector dimensions six and seven. [Gondim and Russo, §4](https://arxiv.org/pdf/1312.1618)

An independent coefficient computation over the field of 1,009 elements checks three full-support representatives. The matrix for the anti-linear operator has ranks 36/36, 49/49 and 49/49. A cone control gives 42/49. The calculation expands every cubic monomial in the equations. [Source](verify_seven_dimensions.cjs) · [Exact ranks](seven-dimension-check.json)
