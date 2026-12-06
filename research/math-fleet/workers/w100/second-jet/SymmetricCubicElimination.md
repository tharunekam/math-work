# Eliminating the symmetric cubic term

Let \(E\) be a finite-dimensional real inner-product space. Let \(c\) and \(d\) be symmetric cubic tensors, written as symmetric bilinear products with
\[
\langle c(x,y),z\rangle=\langle y,c(x,z)\rangle,
\qquad
\langle d(x,y),z\rangle=\langle y,d(x,z)\rangle.
\]
Assume that \(c\) has zero radical and
\[
c(x,d(x,x))=0
\qquad\text{for every }x\in E.
\]
Then \(d=0\).

## Proof

Set
\[
T(a,b,u,v)=\langle c(a,b),d(u,v)\rangle.
\]
The assumed identity gives \(T(a,x,x,x)=0\). Polarization in \(x\) yields
\[
T(a,b,u,v)+T(a,u,b,v)+T(a,v,b,u)=0.
\]
Write this equation with each of \(a,b,u,v\) as its distinguished first argument. Adding the first two equations and subtracting the last two gives
\[
T(a,b,u,v)=T(u,v,a,b).
\]

Extend the products linearly to maps
\(\widehat C,\widehat D:E\otimes E\to E\). The pair-exchange identity becomes
\[
\langle\widehat C s,\widehat D t\rangle
=
\langle\widehat D s,\widehat C t\rangle.
\]
The orthogonal complement of the range of \(\widehat C\) is the radical of \(c\). Thus \(\widehat C\) is surjective. The displayed identity gives
\(\ker\widehat C\subseteq\ker\widehat D\), so there is a linear map \(A:E\to E\) satisfying
\[
\widehat D=A\widehat C.
\]
The same identity and surjectivity imply that \(A\) is self-adjoint.

For every \(x,y\), cubic symmetry gives
\[
\begin{aligned}
\langle c(x,Ax),y\rangle
&=\langle Ax,c(x,y)\rangle\\
&=\langle x,A c(x,y)\rangle\\
&=\langle x,d(x,y)\rangle\\
&=\langle d(x,x),y\rangle.
\end{aligned}
\]
Hence \(c(x,Ax)=d(x,x)\), and
\[
\|d(x,x)\|^2
=
\langle d(x,x),c(x,Ax)\rangle
=
\langle c(x,d(x,x)),Ax\rangle
=
0.
\]
It follows that \(d(x,x)=0\) for every \(x\). Polarization gives \(d=0\).

## A coupled cubic identity

The same conclusion follows from
\[
c(x,d(x,x))-2d(x,c(x,x))=0
\qquad\text{for every }x.
\]
Pairing with \(x\) gives
\(\langle c(x,x),d(x,x)\rangle=0\).
Differentiating this scalar identity in every direction and using cubic symmetry gives
\[
c(x,d(x,x))+d(x,c(x,x))=0.
\]
Together the two vector equations imply \(c(x,d(x,x))=0\), so the theorem applies. This is the remaining coupled equation when the normal linear map vanishes.

## Formalization and provenance

SymmetricCubicElimination.lean implements this argument using the native Cubic and K definitions and the diagonal-determination theorem imported from LinearFieldCore.lean. The latter retains the attribution and MIT license for JD Jones’s underlying Euclidean midpoint implementation. The pair-exchange, quotient-factorization, and squared-norm argument were developed in the W100 research work. [Native source provenance](https://github.com/tharunekam/math-work/blob/6afcb794ad60ddfc4263878ee6dc3dd5aeac0abc/research/math-fleet/workers/w100/second-jet/LinearFieldCore.lean)

The Lean source has 10,173 UTF-8 bytes and SHA-256 ff94e5d7b11cb9c3acf564a4e363d2b217f770842c176aa80f235cce0eb050ef. Algebraic and source reviews are complete. Kernel verification is pending.
