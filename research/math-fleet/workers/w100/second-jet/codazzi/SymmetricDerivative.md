# The quartic obstruction for cubic fields with a totally symmetric derivative

Let \(E\) be a finite-dimensional real Euclidean space, let \(\Omega\subset E\) be connected and open, and let \(p\mapsto C(p)\in\operatorname{Sym}^3E^*\) be \(C^1\). Use the Euclidean inner product to write a symmetric cubic as a commutative product \(C(x,y)\in E\), with self-adjoint multiplication \(C_x(y)=C(x,y)\). Suppose \(J=DC(p)\) is totally symmetric as a four-tensor at every \(p\). This is the Codazzi condition for the cubic in the fixed flat connection. It holds, for example, for a cubic field given by the third derivative of a \(C^4\) scalar potential.

**Theorem.** If this field satisfies the ordinary fourth-order midpoint obstruction at every \(p\in\Omega\), it is constant on \(\Omega\). The theorem holds in every finite dimension and permits arbitrary changing rank. Only the fourth-order equation is used.

The initial catalog theorem and the quartic obstruction come from JD Jones's Euclidean midpoint rigidity work. The bracket and symmetric-derivative arguments below are additional W100 work. Root and the W403 reviewer independently checked the algebra and rank argument. This is a mathematical proof with finite executable controls. It supplies a special case of the catalog problem, whose general statement permits derivatives with a nonsymmetric first slot.

## The Lie brackets of a Euclidean cubic

Fix one value \(C\), define its radical \(N=\{n:C_n=0\}\), and put \(S=N^\perp\). The identity \(\langle C_yz,n\rangle=\langle C_ny,z\rangle\) gives \(S=\operatorname{span}\{C_yz:y,z\in E\}\).

For any \(x\) at which \(C_x\) has maximal rank among all \(C_v\), one has
\[
S=\operatorname{span}\{C_y x,\ [C_y,C_z]x:y,z\in E\}.
\]
Here the commutator of two operators is \([A,B]=AB-BA\). Both kinds of vectors already belong to \(S\). Suppose \(n\) is perpendicular to every one of them. Testing the first kind gives \(C_x n=0\). Testing the second gives, for all \(y,z\),
\[
\langle C_n y,C_x z\rangle=\langle C_n z,C_x y\rangle .
\]
Thus \(C_n\) and \(C_x\) commute.

Write \(K=\ker C_x\), \(U=K^\perp\), \(A=C_x|_U\). On \(U\) the self-adjoint operator \(A\) is invertible. For fixed \(y\), in the decomposition \(U\oplus K\) write
\[
C_{x+ty}=
\begin{pmatrix}A+tP&tQ\\tQ^*&tR\end{pmatrix}.
\]
For sufficiently small real \(t\), \(A+tP\) is invertible. Maximality makes the Schur complement \(tR-t^2Q^*(A+tP)^{-1}Q\) identically zero. Divide successively by \(t\) and by \(t^2\), and take limits, to obtain \(R=0\) and \(Q^*A^{-1}Q=0\). The argument includes indefinite \(A\). If the polar rank is zero then \(C=0\) and the assertion is immediate.

For \(k,k'\in K\), \(\langle C(k,k'),y\rangle=\langle C_y k,k'\rangle=0\), since \(R=0\) for all \(y\). In particular \(C_n\) kills \(K\). Let \(C_x^+\) be \(A^{-1}\) on \(U\) and zero on \(K\). The second identity gives
\[
0=\langle C_y n,C_x^+C_y n\rangle
 =\langle y,C_n C_x^+ C_n y\rangle
\]
for every \(y\). Polarization gives \(C_n C_x^+ C_n=0\). Commutation with \(C_x\) makes \(C_n\) preserve \(U\) and commute there with \(A^{-1}\). It follows that \(C_n^2|_U=0\). Self-adjointness and positive definiteness give \(C_n|_U=0\), hence \(C_n=0\). This proves the bracket span.

## Invariant scalar functions

Suppose \(g:E\to\mathbb R\) is \(C^2\) and
\[
C_x\nabla g(x)=0 \qquad(x\in E).
\]
The gradient is perpendicular to \(C_yx\), so each linear vector field \(x\mapsto C_yx\) annihilates \(g\). Its commutators also annihilate \(g\). The bracket span shows \(\nabla g(x)\in N\) at every maximal-rank \(x\). Such points form a dense open subset of \(E\), since a nonzero maximal minor is a polynomial and its nonvanishing set is dense. The zero cubic satisfies the conclusion directly. Continuity extends \(\nabla g\in N\) to all \(E\). Integrating along the segments parallel to \(S\) gives \(g(x)=g(\pi_N x)\). Conversely every such function satisfies the displayed equation.

The same commutation can be read directly from one derivative. If \(g\) is \(C^2\), differentiating \(C_x\nabla g(x)=0\) gives \(C_{\nabla g(x)}=-C_x\operatorname{Hess} g(x)\). Taking adjoints reverses the two factors, so the Hessian commutes with \(C_x\) and \(C_{\nabla g(x)}\) also commutes with \(C_x\).

In particular, for every positive degree, a homogeneous polynomial whose gradient is killed by \(C_x\) is the pullback of a polynomial on \(N\). Its polarized symmetric tensor is supported only in \(N\). The equivalence permits singular cubic Hessian pencils of arbitrary generic corank.

## The symmetric first-jet symbol

At a fixed \(p\), identify the totally symmetric four-tensor \(J\) with its vector-valued symmetric trilinear contraction \(J(v,w,z)\). Let \(F(v)=C(v,v)\) and \(G(v)=J(v,v,v)\). The original fourth obstruction is
\[
2C(v,J_v(v,v))+5J_{C(v,v)}(v,v)-4J_v(v,C(v,v))=0.
\]
The last two terms combine by total symmetry, giving
\[
2C_vG(v)+J(v,v,F(v))=0.
\]
Pairing with \(v\) gives \(3\langle F(v),G(v)\rangle=0\). Differentiating this zero scalar in an arbitrary direction \(w\) gives
\[
\langle w,2C_vG(v)+3J(v,v,F(v))\rangle=0.
\]
Subtracting gives \(J(v,v,F(v))=0\) and \(C_vG(v)=0\). Apply the invariant-function result to \(g(v)=J(v,v,v,v)/4\). Its gradient is \(G\), hence \(J\) is pulled back from \(\operatorname{Sym}^4 N^*\). Every tensor supported on \(N\) conversely kills each original quartic term. Therefore the kernel of the fourth-order symbol restricted to totally symmetric derivatives is **exactly** \(\operatorname{Sym}^4 N^*\).

## Changing rank

On any open patch where the flattening rank of \(C(p)\) is constant, \(N_p=\ker(v\mapsto C(p)_v)\) is a \(C^1\) subbundle. Arbitrary \(n_1,n_2,n_3\in N_p\) extend to \(C^1\) local radical sections. Differentiate \(C(q)(n_1(q),n_2(q),n_3(q))=0\) at \(p\) in any direction \(w\). Each term differentiating a section still contains radical arguments of \(C(p)\), so \(DC(p)(w,n_1,n_2,n_3)=0\). The pointwise kernel characterization had already killed every component of \(DC(p)\) with any slot in \(N_p^\perp\). Thus \(DC=0\) on the patch.

The union of these patches is dense. In each nonempty open set choose a point of maximum flattening rank on that set. A nonzero minor, or the identically zero case, gives a neighborhood of constant rank. By continuity \(DC=0\) everywhere, and connected openness yields global constancy.

## Reproducible finite checks

Run the adjacent JavaScript file with Node. It checks the original coefficients \(2,5,-4\), their contraction, and the differentiated scalar identity using the exact degree-five central difference at eleven vector pairs for each of seven examples. It also computes bracket ranks modulo 1009, including the Hessian-singular binary and ternary Perazzo pencils whose polar ranks are four and six but whose first bracket spans have dimensions five and nine. Six examples check the restricted quartic symbol against the predicted radical kernel, including positive radical dimension. The universal conclusions follow from the arguments above.
