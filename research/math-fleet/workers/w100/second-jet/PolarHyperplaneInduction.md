# Polar hyperplane induction for unrestricted quartic injectivity

Let \(h\) be any essential cubic in any finite number of variables. Essentiality means that its common trilinear radical is zero. A nonempty real Zariski-open set of coordinate changes gives trivial kernel for the unrestricted first-jet quartic. This holds separately for ordinary real \(h\) and \(\mathrm{GL}_n(\mathbb R)\), and for the real part of holomorphic \(h\) and \(\mathrm{GL}_n(\mathbb C)\). The Hessian determinant may vanish identically. This theorem concerns generic coordinate representatives on each individual orbit, including singular and Hessian-degenerate orbits.

The quartic on a real Euclidean space is
\[
 Q_C(J)(x)=2C(x,J_x(x,x))+5J_{C(x,x)}(x,x)-4J_x(x,C(x,x)).
\]
The domain is all of \(E^*\otimes\operatorname{Sym}^3 E^*\). At an injective value, any \(C^1\) quartic solution is constant on its connected domain by openness of full matrix rank and the open-and-closed fiber argument. Good coordinate changes form an open dense subset of the group. A given exceptional representative may have its own nonzero first-jet kernel. [Orbit and fiber argument](CubicOrbitInjectivity.md)

## Selecting a polar hyperplane when the Hessian has full generic rank

Write \(T\) for the lowered symmetric trilinear form of \(h\). For \(e\) with \(h(e)\ne0\) let \(H_e=\ker T(e,e,\cdot)\). If the original Hessian determinant is not identically zero, then for general \(e\) the restriction \(r=h|_{H_e}\) has the same property. To see this, first choose \(u\) for which \(T(u,\cdot,\cdot)\) is nonsingular. In dimension \(n\ge3\) there exists a hyperplane \(H\) through \(u\) on which this bilinear form stays nonsingular. An orthogonal vector defining \(H\), for this bilinear form, may be any nonisotropic vector in \(u^\perp\). The subspace \(u^\perp\) of dimension \(n-1\) cannot be totally isotropic, since a totally isotropic space has dimension at most \(\lfloor n/2\rfloor\). Thus the Hessian of the restricted cubic on this \(H\) is nonsingular at \(u\). The same property holds on a nonempty Zariski-open set of hyperplanes, as seen by writing the restricted Hessian polynomial in a local basis and retaining one nonzero coefficient.

The polar map \(e\mapsto T(e,e,\cdot)\) is dominant because its differential is the generically nonsingular Hessian. Its image therefore meets the open set of good hyperplanes. We can choose \(e\) there with \(h(e)\ne0\). For ordinary real cubics all conditions are real polynomials and a general real choice works. For holomorphic cubics take complex coordinates. The one-variable case and all essential binary and ternary cases are available as base cases. [Binary certificates](CubicOrbitInjectivity.md)

## Every essential cubic has a good polar hyperplane

For the dimension induction it suffices that \(r=h|_{H_e}\) is essential. The preceding paragraph proves more for a generically invertible Hessian. We now prove the required statement when the Hessian determinant vanishes identically. Work over \(\mathbb C\), write \(V\) for the space of variables and put
\[
 q_u(e)=T(u,e,e),\qquad C_u(v)=T(u,v,\cdot),\qquad F(e)=T(e,e,\cdot),
 \qquad W=\{q_u:u\in V\}\subset\operatorname{Sym}^2 V^* .
\]
Essentiality means \(u\mapsto q_u\) is injective, so \(\dim W=n\), and the polar image \(F(V)\) spans \(V^*\). Its projective closure \(Y\) is irreducible and nondegenerate.

Let \(r_0\) be the generic rank of \(C_u\). The projective polar image has dimension \(r_0-1\) by the generic differential rank in characteristic zero and homogeneity. If \(r_0\le2\), this projective image is a point or a curve. In the curve case a general projective line in the domain has nonconstant polar image since two general points have distinct images. Its image is therefore dense in \(Y\). The polars restrict to quadrics on a projective line, a three-dimensional space of polynomials. Their image spans at most a projective plane. In the point case the span is a point. Thus essentiality forces \(n\le3\), already covered by the binary and ternary base cases.

Suppose \(3\le r_0<n\). Consider the incidence of pairs \(([e],[u])\) with \(F(e)\ne0\) and \(F(e)(u)=q_u(e)=0\). Over the open nonbase locus of \(e\) it is a projective hyperplane bundle, hence irreducible. For general \(u\) the quadric \(q_u=0\) is irreducible and reduced, since its rank is at least three. The vectors \(F(e)\) with \(q_u(e)=0\) span \(u^\perp\subset V^*\), where \(u^\perp\) here denotes the covectors annihilating \(u\). Indeed, an annihilator \(w\) gives a quadratic \(q_w\) vanishing on the quadric. It must be a scalar multiple of \(q_u\), so essentiality gives \(w\in\mathbb C u\). Removing base points with \(F(e)=0\) does not change the span.

The subspace \(u^\perp\) is not contained in \(\operatorname{im} C_u\). If \(r_0<n-1\) this follows from dimensions. Otherwise containment gives equality, so symmetry of \(C_u\) puts \(u\) in its kernel and \(F(u)=0\), which fails for general \(u\). On the constant-rank locus of \(u\), incidence pairs satisfying \(F(e)\notin\operatorname{im}C_u\) form an open subset. The span calculation shows this subset is nonempty and hence dense in the irreducible incidence. Consequently for general \(e\) it contains a dense open of the fiber \(\mathbb P(H_e)\). This last assertion also follows by applying the fiber-dimension bound to its closed complement.

Fix such \(e\) and put \(\ell=F(e)\). If \(v\in H_e\) is in the radical of \(h|_{H_e}\), then \(C_uv\in\mathbb C\ell\) for every \(u\in H_e\). But \(C_u v\) is also in \(\operatorname{im} C_u\). Thus \(C_uv=0\) for a dense open of \(u\in H_e\), hence for all \(u\) in this hyperplane. By symmetry \(C_v\) kills \(H_e\), and \(q_v\) is a multiple of \(\ell^2\).

For general \(\ell\in Y\), its square is not in \(W\). Otherwise closedness puts \(\ell^2\in W\) for all \(\ell\in Y\). Choose \(n\) independent \(\ell_i\) in \(Y\). Their independent squares form a basis of \(W\). In this basis any \(\ell\) with \(\ell^2\in W\) has at most one nonzero coordinate because all cross terms vanish. This places \(Y\) in \(n\) projective points, contradicting irreducibility and its span. Hence \(q_v=0\), so \(v=0\) by essentiality. This proves the generic polar section is essential. We may also impose \(h(e)\ne0\).

All ordinary real conditions just obtained descend from the complexification. A real essential cubic stays essential after extension of scalars, and the good polar sections form a nonempty Zariski-open subset of the parameter space, defined over the reals. Real points are Zariski dense. In the holomorphic real-part case choose the complex \(e\) just constructed and take the realification of the resulting coordinate splitting. The real parameter scaling and the real harmonic kernel calculation below preserve the conjugate part of \(h\) throughout.

## Passing from a good hyperplane to the whole space

Let \(z\) be the coordinate along \(e\) and \(x\) the coordinates on \(H_e\). Choose the coordinates on \(H_e\) supplied by the induction hypothesis. The full coordinate basis may be nonorthogonal before the change. It defines the new representative evaluated in the fixed standard Euclidean metric. Since \(T(e,e,H_e)=0\), substituting \(tx\) for \(x\) gives a family
\[
 C(t)=C_0+t^2C_2+t^3C_3,\qquad
 h(t)=a z^3+t^2 z q(x,x)+t^3 r(x),\qquad a\ne0.
\]
Constants absorbed in \(q\) do not affect its slot support. The parameter \(t\) is real, also when taking real parts. Every nonzero \(t\) is an allowed coordinate change.

If \(Q_{C(t)}\) never had full rank, its polynomial matrix would have a nonzero kernel over \(\mathbb R(t)\). Clear denominators and remove the common power of \(t\) to obtain \(J(t)=J_0+tJ_1+\cdots\), \(J_0\ne0\). Missing higher coefficients are zero. Linearity in \(C\) and \(J\) gives \(Q_{C_0}(J_0)=Q_{C_0}(J_1)=0\).

## One real cubic line

Write \(E=\mathbb R e\oplus H\) in the new Euclidean coordinates. The exact diagonal kernel theorem gives
\[
 \ker Q_{a z^3}=H^*\otimes\operatorname{Sym}^3 H^* .
\]
Consequently both \(J_0\) and \(J_1\) vanish if any of their four lowered slots is \(e\), including the derivative slot. Its finite proof splits into the ten integer exact-support blocks recorded in the diagonal certificate. [Diagonal kernel theorem](../quartic-rigidity/OrthogonalCubicRigidity.md) · [Lean finite block check](../quartic-rigidity/DiagonalBlocks.lean)

For every \(x\in H\) one has \(C_0(x,\cdot)=C_0(x,x)=0\), hence \(Q_{C_0}(K)(x)=0\) for **every** jet \(K\). For a jet \(J\) supported in \(H\), \(J_x(x,x)\in H\), \(J_e(x,x)=0\) and \(J_x(x,e)=0\). Define \(q_2\) by \(C_2(u,v)=q_2(u,v)e\) for \(u,v\in H\). A direct substitution into the original equation gives the full vector identity
\[
 Q_{C_2}(J)(x)=2q_2(x,J_x(x,x))e .
\]
The component along \(e\) can be nonzero. Its projection to \(H\) always vanishes. Thus the projection of the order-two equation onto \(H\) vanishes termwise, and that of the order-three equation
\[
 Q_{C_0}(J_3)+Q_{C_2}(J_1)+Q_{C_3}(J_0)=0
\]
is exactly \(Q_r(J_0|_H)=0\). By the choice of \(r\), this forces \(J_0=0\), contradicting the formal kernel. The companion computation checks 144 projections and vector equalities against the literal original quartic.

## A harmonic real plane

Now \(A\) is the complex coordinate line, regarded as a real plane, and \(N\) is the realification of the complex polar hyperplane. Normalize \(C_0\) in \(A\) to the product \(C(a,b)=\overline{ab}\), using a complex scalar change of \(z\). Its full kernel consists of jets supported on \(N^4\) and one phase mode for each real normal covector, with slot type \(A^3 N\). For a covector represented by \(\sigma\in N\) and a fixed quarter turn \(L\) in \(A\), the phase is
\[
 J_n(a,b,c)=-\tfrac13\langle\sigma,n\rangle\langle L C(a,b),c\rangle,\qquad
 J_a(n,b,c)=\langle\sigma,n\rangle\langle C(La,b),c\rangle.
\]
These equations, symmetry of the last three slots and zero otherwise define the tensor. They describe unrestricted jets, allowing the cubic and its complex structure to vary. [Full kernel of a harmonic block with a radical](MixedCubicBlockRigidity.md)

Lower the vector output of the quartic. It now has five slots, one output and four polarized test slots. Contracting \(C\) and \(J\) uses one index in each tensor. Its basis vector belongs to \(A\) or to \(N\), so the two contracted slots have the same type. Here \(C_0\) has type \(A^3\), \(C_2\) has type \(AN^2\), and \(C_3\) has type \(N^3\). Components can be selected by scaling \(A\)-inputs and by distinguishing the output subspace.

In the all-\(N\) component, \(Q_{C_0}(J_3)\) vanishes. The two possible types \(N^4,A^3N\) of \(J_1\) both give zero there against \(C_2\). Thus the same order-three equation gives \(Q_r(J_{0,\mathrm{intrinsic}})=0\), so the intrinsic term of \(J_0\) vanishes. Only its phase \(\sigma\) can remain.

Select the \(A^3N^2\) component of the order-three equation. The product \(C_2,J_1\) has possible remaining degrees \(AN^4,A^2N^3,A^4N\) and hence drops out. From \(C_0,J_3\) only \(J_3\) of type \(A^2N^2\) contributes. Restrict the two normal slots to a fixed unit \(n\in N\). This part is precisely \(Q_{C_0}(K)\) for an arbitrary \(A^2n^2\) jet on the three-dimensional space \(A\oplus\mathbb R n\). In the remaining \(C_3,J_{0,\mathrm{phase}}\) contraction the single normal index of the phase meets one index of \(C_3\). Both other indices of \(C_3\) are \(n\). Therefore this part is exactly \(r(\sigma,n,n)\) times \(Q_{n^3}\) of the unit-normal phase, with the same normalization as above.

There are seven \(A^2n^2\) jet coefficients. They supply seven columns \(Q_{C_0}(K)\). The eighth column \(Q_{n^3}(3\,\mathrm{phase})\) is independent. In the basis \((\operatorname{Re}z,\operatorname{Im}z,n)\), order the seven columns by lexicographic sorted cubic triple followed by derivative index, retaining exact type \(A^2n^2\). For the eight scalar rows \((x_0,x_1,x_2;\mathrm{output})\) in the receipt, the integer matrix is
\[
 \begin{pmatrix}
4&8&2&-8&-4&-2&-2&14\\
-4&-8&-2&-2&4&-2&-12&0\\
0&8&0&-20&8&8&-12&-12\\
0&0&7&0&0&0&0&0\\
0&-8&0&0&0&3&0&7\\
-4&0&6&0&0&0&0&0\\
4&-8&2&8&-4&2&-2&-14\\
4&-8&2&-2&-4&-2&12&0
 \end{pmatrix}.
\]
Its determinant is \(-162971648\), with residue \(14\bmod1009\). Hence \(r(\sigma,n,n)=0\) for every unit \(n\). Polarization gives \(r(\sigma,\cdot,\cdot)=0\). The chosen restricted form has full support, so \(\sigma=0\). This proves the complex-coordinate induction with the original real first-jet space.

## Independent checks on singular forms

The incidence argument covers all essential Hessian-degenerate cubics. The following additional calculations test concrete representatives. Reducibles in arbitrary dimension were handled by the linear-times-quadratic result. In at most four variables, a cubic with identically zero Hessian is a cone. In five variables the irreducible noncone is, up to complex projective equivalence,
\[
 P=Xu^2+2Yuv+Zv^2 .
\]
In six variables the form is \(P+D(s,u,v)\). These are the respective descriptions in Theorems 4.2 and 4.3 of Gondim and Russo. [On cubic hypersurfaces with vanishing Hessian](https://arxiv.org/abs/1312.1618)

Shifts of \(X,Y,Z\) by linear forms absorb all terms of \(D\) of degree at least two in \(u,v\). The remaining terms are \(a s^3+s^2\ell(u,v)\). If \(a\ne0\), translating \(s\) by a linear form removes the \(s^2\ell\) term, with the resulting terms of higher \(u,v\) degree absorbed as before. Rescaling the spectator gives \(P+s^3\). Otherwise \(\ell\ne0\) by essentiality. A linear change of \(u,v\), with its inverse action on \(X,Y,Z\), gives \(P+s^2u\) after rescaling. Each normalized cubic has an injective ordinary real representative and injective holomorphic real-part representative.

The verifier checks all three models using simultaneous sign changes of variables that preserve each monomial. For \(P\), flipping \(u\) or \(v\) gives three symmetry-inequivalent characters. The ordinary real minor sizes and residues are \((46,738),(43,292),(43,26)\). For its holomorphic real part the corresponding values are \((568,643),(544,1006),(544,647)\). The omitted fourth character is equivalent to the second by interchanging \(u,v\) and \(X,Z\). The complete dimension-six receipts include minors up to \(1400\) rows and columns. Polynomial density transfers these explicit coordinate representatives to a nonempty real Zariski-open subset of each orbit as in the preceding paper. The verifier also checks the ordinary and holomorphic versions of the cubic determinant of the symmetric Hankel matrix with first row \((a,b,c)\), second row \((b,c,d)\) and third row \((c,d,e)\).

The quartic identity used here is due to JD Jones in work on the Euclidean dual-midpoint conjecture of Frank Nielsen and Kazuki Okamura. These are mathematical proofs with exact finite calculations. The general induction awaits Lean formalization. [Nielsen and Okamura](https://arxiv.org/abs/2609.07551) · [Companion verifier](verify-polar-hyperplane-induction.mjs) · [Exact outputs](polar-hyperplane-induction-verification.json)
