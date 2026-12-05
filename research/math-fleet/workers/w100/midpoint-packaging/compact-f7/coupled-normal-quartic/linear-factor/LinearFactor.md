# The normal equations for an active cubic with a real linear factor

Let U be a finite-dimensional real Euclidean space. Let f be a nonzero homogeneous cubic on U with full essential dimension: no nonzero direction has identically zero derivative. Write F=grad f and H=Hess f. We identify covectors and vectors using the Euclidean metric. Suppose that a linear map M on U and a second homogeneous cubic d, with G=grad d and J=Hess d, satisfy, for all X,
$$
5\langle MF,F\rangle-2\langle H(X)MX,F\rangle=0,
\qquad H(X)G-2J(X)F+H(X)^2MX+5H(X)MF-2H(MX)F=0.
$$
These are the scalar normal-output and one-normal active-output equations for the midpoint quartic. Scaling the active cubic and its associated symmetric tensor consistently gives this gradient convention. We use only those pointwise equations. The result concerns the movement of the active support.

**Theorem.** If f has a real linear factor, then M is skew-adjoint. In horizontal coordinates as below, M=0 when the horizontal quadratic form is nondegenerate and nonscalar, and also when it is degenerate. For every proper-rank patch of the midpoint problem satisfying these hypotheses pointwise, the support-projector argument therefore applies. If a real cubic factors over the complex numbers, either it has a unique linear factor or its irreducible factors are three linear forms, counted with multiplicity. In the latter case conjugation fixes at least one of those three. Either way the fixed complex line equation can be scaled to real coefficients.

Choose an orthonormal coordinate z for the real factor, and denote its orthogonal complement by horizontal x. Write
$$
 f=z(Q(x)+2z h^T x+c z^2),\quad Q(x)=x^T D x,\qquad
 M=\begin{pmatrix}N&u\\p^T&l\end{pmatrix}.
$$
Here D is real symmetric. If Q vanishes identically, f is z² times a linear form and the active dimension is at most two. the independent binary classification applies. More generally, the kernel of D cannot contain a nonzero vector orthogonal to h, since its directional derivative on f would vanish. Thus D has corank zero or one, and in corank one h pairs nontrivially with the kernel.

### The active equation on the horizontal hyperplane

Contract the vector equation with X. The symmetry of the cubic and Euler's rule H(X)X=2F give G dot F=5(MF) dot F. At z=0, F=Q e_z. Consequently d_z(x,0)=5lQ(x), and the horizontal part of J(X)e_z is 10lDx. The scalar equation on the same hyperplane gives
$$
 (Dx)^TNx+2(h^Tx)(p^Tx)=5lQ(x)/4.
$$
For any vector W, the horizontal part of H(x,0)W is 2Dx times its z-component. In the projected active equation the terms HG, -2JF and 5HMF cancel. The remaining equation is
$$
 Dx\big((Dx)^TNx+2(h^Tx)(p^Tx)\big)
 =Q(x)\big(DNx+2h(p^Tx)\big).
$$
Cancelling the nonzero polynomial Q gives the matrix identity
$$
 DN+2hp^T=aD,\qquad a=5l/4. \tag{1}
$$

### Invertible nonscalar D

For the scalar equation put V=5MᵀF−2H(X)MX, so V dot F vanishes. At z=0, V_z vanishes and V_horizontal=5Qp−4(p^Tx)Dx. The coefficient of z in V dot F, computed modulo Q, shows Q divides (p^Tx)R(x), where R(x)=xᵀD²x. When the horizontal dimension is at least three, Q is irreducible over the complex numbers since its rank is at least three. Divisibility Q|R would make D² a scalar multiple of D and thus D scalar. In horizontal dimension two, orthogonally diagonalize D with two distinct nonzero eigenvalues. The two equations Q=R=0 then force each squared coordinate to vanish, so the binary quadrics are relatively prime. This proves Q and R are relatively prime in every nonscalar case. It follows that p=0, and (1) gives N=aI.

Set v=x+gz with g=D⁻¹h to put f=z(vᵀDv+c' z²). The horizontal dual coordinates ∇v have Gram matrix I+ggᵀ, with cross column g against ∇z. In these coordinates M still has horizontal block aI and lower row (0,l). denote the new horizontal part of its last column by u. The dual-coordinate vector V is 5MᵀF−2(dF)[MX], with F=(2z Dv,Q+3c'z²). the scalar equation now pairs these coordinates using their Gram matrix. Its components are
$$
 V_v=(6a-4l)zDv-4z^2Du,\qquad
 V_z=6z u^TDv+3c'l z^2 .
$$
The term of bidegree zv³ gives (6a−4l)gᵀDv+6uᵀDv=0. The term z²v² then gives
$$
 2(6a-4l)R(v)+(3c'l-4g^TDu)Q(v)=0.
$$
Independence of Q and R gives 6a−4l=0. with a=5l/4 this forces a=l=u=0. The conclusion holds for arbitrary h, including h having components in multiple eigenspaces and repeated eigenvalues of D besides the case D is scalar.

### Invertible scalar D

Scale f to D=I. For each horizontal vector x choose the at-most-three-dimensional Euclidean subspace E spanned by x,h,e_z. The gradient F takes E into E. By polarization c(E,E) is contained in E, hence c(w,·), w in E, preserves E and E-perpendicular. The restriction of the scalar equation to E therefore involves precisely the compressed operator pr_E M|E and the restricted cubic. The restricted cubic has full essential support whenever E has a nonzero horizontal part, since its horizontal quadratic form is positive definite. The directly verified binary/ternary scalar normal theorem gives skewness of this compression. In dimension one the identity immediately gives M=0. Since each X lies in such an E, <MX,X>=0 for every X, hence M is skew. This case does not require h to lie in a preselected coordinate. An elementary coefficient replay for normalized ternary circles is given in the companion source.

### Corank-one D

Let the horizontal coordinates be (x,y), with y spanning the kernel and D₀ invertible on the x-space. Let k=h_y, which is nonzero. The y-row of (1) gives p=0 and the remaining rows give N=((aI,0),(dᵀ,e)). Shear v=x+gz and Y=y+g₀z to put f=z(vᵀD₀v+2kYz), by completing the horizontal square and absorbing the z² term in Y. Its dual Gram has horizontal Schur complement I. In these variables write
$$
 M=\begin{pmatrix}aI&0&u\\d^T&e&w\\0&0&l\end{pmatrix},
 \quad F=(2zD_0v,2kz^2,Q(v)+4kYz).
$$
For V=5MᵀF−2(dF)[MX], direct differentiation gives
$$
 V_v=(6a-4l)zD_0v+(10kd-4D_0u)z^2,\quad
 V_Y=(10ke-8kl)z^2,
$$
$$
 V_z=z(6u^TD_0-8kd^T)v+2kwz^2+4k(3l-2e)Yz .
$$
The Y² coefficient in the scalar equation gives e=3l/2. V is then independent of Y, and the coefficient of Y gives <V,∇z>=0. Pairing its remaining coordinates by the Schur complement leaves exactly 2z(D₀v)ᵀV_v+2kz²V_Y=0. From z²v² obtain 6a−4l=0, hence l=a=e=0. From z³v obtain 10kd−4D₀u=0. Now V_v=V_Y=V_z=0, so that 6D₀u−8kd=0 and w=0. Therefore d=u=w=0. This argument imposes neither a sign condition nor a multiplicity condition on D₀.

### The scalar equation by itself

In orthonormal (x,y,z), with horizontal x in a real space of dimension at least two, choose an invertible symmetric D, a skew B commuting with D, k≠0 and g with Bg≠0. Put
$$
 f=z((x+gz)^TD(x+gz)+2kyz),\quad
 M(x,y,z)=(Bx-4Bg\,z,-2\langle DBg,x\rangle/k,0).
$$
This cubic has full essential dimension. Set v=x+gz, a=Bg and h=Da. Then g·h=0. writing F=(U,V,W) gives U=2zDv, V=2kz² and W=Q(v)+2zgᵀDv+4kyz. Along dot X=MX one has dot U=BU−10z²h, dot V=0 and dot W=−20z hᵀv. Hence D(|F|²)[MX] and 5(MF) dot F are both −20z²hᵀU−40zW hᵀv. Nevertheless M is non-skew, and (1) rules it out of the coupled system. For D=I₂, k=1, g=e₁ and B(x,y)=(−y,x), the explicit four-variable cubic is z((x+z)²+y²+2tz), with M(x,y,t,z)=(−y,x−4z,−2y,0). Extending by orthogonal cubes w³ gives absolutely irreducible singular scalar counterexamples in every rank at least five: the initial four-variable f has a simple z factor and is not a cube in its rational function field. induction uses the valuation one of the previous irreducible polynomial. The coupled obstruction on the four-dimensional block persists.

### Provenance

JD Jones authored the Euclidean midpoint rigidity problem and its native coefficient calculus. This note supplies an independent linear-factor case analysis of the resulting coupled normal equations. Its scope is the movement of the active support. The intrinsic tangential quartic remains a separate problem.

The companion `verify-linear-factor.js` compares the projected active and scalar identities using exact integer polynomial coefficients in horizontal dimensions two through five. It also checks the centered scalar vectors in both rank cases and verifies the explicit nonskew rank-four example. Run `node verify-linear-factor.js` to reproduce the 199 equalities. The arbitrary-dimensional conclusion follows from the matrix calculation above.
