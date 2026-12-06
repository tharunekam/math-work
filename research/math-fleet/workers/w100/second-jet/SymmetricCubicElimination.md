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

## Classification using the radical

Let
\[
N=\{n\in E\mid c(n,v)=0\text{ for every }v\in E\},
\qquad U=N^\perp.
\]
The composition identity \(c(x,d(x,x))=0\) is equivalent to
\[
d(v,w)\in N\qquad\text{for all }v,w\in E.
\]
By cubic symmetry, this also means that \(d\) vanishes whenever one of its arguments lies in \(U\).

The pair-exchange identity gives, for \(n\in N\),
\[
\langle c(a,b),d(n,v)\rangle
=
\langle d(a,b),c(n,v)\rangle
=
0.
\]
Since \(U\) is the span of the values \(c(a,b)\), it follows that \(d(n,v)\in N\). For \(u\in U\), cubic symmetry then gives
\[
\langle d(u,n),v\rangle=\langle u,d(n,v)\rangle=0
\]
for every \(v\), hence \(d(u,n)=0\). Consequently \(d(U,U)\subseteq U\) and \(d(N,N)\subseteq N\).

The restrictions of \(c\) and \(d\) to \(U\) satisfy the composition identity, and the restricted \(c\) has zero radical. The theorem therefore gives \(d|_{U\times U}=0\). Decomposing arbitrary arguments into their \(U\) and \(N\) components proves the stated classification. Its converse follows directly from the definition of \(N\).

## Other coefficients in the residual identity

For a real coefficient \(\lambda\), suppose
\[
c(x,d(x,x))-\lambda d(x,c(x,x))=0
\]
for every \(x\). When \(\lambda\ne1\), contraction with \(x\) forces
\(\langle c(x,x),d(x,x)\rangle=0\). Differentiation gives the sum of the two cubic compositions equal to zero. If also \(\lambda\ne-1\), their separate vanishing follows. Thus the radical classification applies, and zero radical implies \(d=0\).

Both exceptional coefficients occur. At \(\lambda=1\), every choice \(d=c\) satisfies the residual identity. At \(\lambda=-1\), take the symmetric cubic products on \(\mathbb R^2\) with diagonal values
\[
c(v,v)=(x^2-y^2,-2xy),
\qquad
d(v,v)=(2xy,x^2-y^2),
\qquad v=(x,y).
\]
Here \(c\) has zero radical, and
\[
c(v,d(v,v))=-d(v,c(v,v))
=(x^2+y^2)(y,-x).
\]
These are nonzero products satisfying the exceptional residual identity.

## Formalization and provenance

SymmetricCubicElimination.lean implements this argument using the native Cubic and K definitions and the diagonal-determination theorem imported from LinearFieldCore.lean. The latter retains the attribution and MIT license for JD Jones’s underlying Euclidean midpoint implementation. The pair-exchange, quotient-factorization, and squared-norm argument were developed in the W100 research work. [Native source provenance](https://github.com/tharunekam/math-work/blob/6afcb794ad60ddfc4263878ee6dc3dd5aeac0abc/research/math-fleet/workers/w100/second-jet/LinearFieldCore.lean)

The Lean source has 10,173 UTF-8 bytes and SHA-256 ff94e5d7b11cb9c3acf564a4e363d2b217f770842c176aa80f235cce0eb050ef. Algebraic and source reviews are complete. Kernel verification of the zero-radical theorem and its coefficient-two residual corollary is pending. The radical classification and the remaining coefficient cases have mathematical proofs above, with their Lean formalization pending.
