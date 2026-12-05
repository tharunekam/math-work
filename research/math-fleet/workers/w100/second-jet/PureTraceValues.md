# Rigidity through a nonzero pure-trace cubic value in every dimension

Let \(V\) be a finite-dimensional real Euclidean space and let \(\Omega\subseteq V\) be connected and open. For \(b\in V\), define the symmetric cubic tensor
\[
 C_b(v,w)=\langle b,v\rangle w+\langle b,w\rangle v+\langle v,w\rangle b.
\]
Its scalar cubic is \(C_b(v,v,v)=3\langle b,v\rangle|v|^2\).

Let \(C:\Omega\to\operatorname{Sym}^3(V)\) be \(C^2\) and satisfy JD Jones's midpoint quartic
\[
 Q_C(DC)(v)=0,\qquad
 Q_C(J)(v)=2C(v,J_v(v,v))+5J_{C(v,v)}(v,v)-4J_v(v,C(v,v)).       \tag{1}
\]
If \(C(p)=C_b\) for some \(p\in\Omega\) and \(b\ne0\), then \(C\) is constant on \(\Omega\).

The proof uses the first spatial derivative of (1), including the symmetry of the genuine second derivative. All neighboring tensor values are allowed to range over the full cubic-tensor space. The quartic and its Euclidean tensor convention come from JD Jones's original development. [JD Jones's jet source](https://github.com/JD-Jones-ASES/EuclideanMidpointRigidity/tree/4929a3c843e8b8c2905581575d9d5644694e0c79)

## Normalization and linear maps

Scaling the whole field by a nonzero real number scales (1) by its square. Orthogonal changes of coordinates preserve its contractions. Normalize \(|b|=1\) and write \(W=b^\perp\).

A first jet \(J\) is a linear map \(V\to\operatorname{Sym}^3(V)\). A symmetric second jet \(H\) is a symmetric bilinear map \(V\times V\to\operatorname{Sym}^3(V)\). Write \(H_w(l)=H(w,l)\), and define
\[
 (A_C H)_w=Q_C(H_w),\qquad R(J)_w=Q_{J_w}(J).
\]
Differentiation of (1) gives
\[
 A_C(D^2C)+R(DC)=0.                                      \tag{2}
\]

The main algebraic facts are
\[
 \ker Q_{C_b}
   =\{J\mid J_w=C_{Dw},\ D^*=-D,\ Db=0\},                  \tag{3}
\]
\[
 A_{C_b}\ \text{is injective},                            \tag{4}
\]
and
\[
 J\in\ker Q_{C_b},\quad R(J)\in\operatorname{im}A_{C_b}
       \quad\Longrightarrow\quad J=0.                    \tag{5}
\]

## Complete coefficient proof of the kernel

For an outer direction \(w\in V\), decompose the scalar cubic of \(J_w\) on \(u+tb\), where \(u\in W\),
\[
 J_w(u+tb,u+tb,u+tb)
 =A_w(u,u,u)+3t\langle B_wu,u\rangle
     +3t^2\langle d_w,u\rangle+t^3e_w.
\]
Here \(A_w\) is a symmetric cubic on \(W\), \(B_w\) is a self-adjoint endomorphism of \(W\), \(d_w\in W\), and \(e_w\in\mathbb R\). Every coefficient depends linearly on \(w\). Euclidean duality also writes \(A_w(u,u)\in W\).

Put \(s=|u|^2\). The transverse and axial coefficients of \(t^4\) in \(Q_{C_b}(J)(u+tb)\) are respectively
\[
 5d_b,\qquad 9e_b.
\]
They give \(d_b=e_b=0\). With these set to zero, the \(t^3\) coefficients are
\[
 14B_bu,\qquad 4e_u.
\]
Thus \(B_b=0\) and \(e_w=0\) for every \(w\in V\).

The remaining coefficients are as follows.

| Power of \(t\) | Component in \(W\) | Component along \(b\) |
| --- | --- | --- |
| \(0\) | \(2\langle B_uu,u\rangle u+s(5A_b(u,u)-4B_uu)\) | \(2A_u(u,u,u)-4s\langle d_u,u\rangle\) |
| \(1\) | \(4A_u(u,u)+4\langle d_u,u\rangle u-4sd_u\) | \(12\langle B_uu,u\rangle+2A_b(u,u,u)\) |
| \(2\) | \(4B_uu+9A_b(u,u)\) | \(14\langle d_u,u\rangle\) |

The last axial equation shows that \(D:W\to W\), defined by \(Du=d_u\), is skew-adjoint.

Taking the inner product with \(u\) of the transverse \(t^2\) equation gives
\[
 4\langle B_uu,u\rangle+9A_b(u,u,u)=0.
\]
Subtracting three times this equation from the axial \(t^1\) equation gives
\(-25A_b(u,u,u)=0\). Cubic polarization implies \(A_b=0\), and the transverse equation then gives \(B_uu=0\) for every \(u\).

Polarization of the latter identity gives \(B_wu=-B_uw\). For
\(T(w,u,z)=\langle B_wu,z\rangle\), this is skew-symmetry in the first two slots, while self-adjointness of \(B_w\) gives symmetry in the last two. The complete cycle is
\[
\begin{aligned}
 T(a,b,c)&=T(a,c,b)=-T(c,a,b)=-T(c,b,a)\\
        &=T(b,c,a)=T(b,a,c)=-T(a,b,c).
\end{aligned}
\]
Thus \(T=0\) and every \(B_w=0\).

The transverse \(t^1\) equation now reduces to
\[
 A_u(u,u)=sDu.
\]
On \(W\), define \(T_w=A_w-C_{Dw}\). Skew-adjointness gives
\(C_{Du}(u,u)=sDu\), hence \(T_u(u,u)=0\). Differentiate the zero scalar polynomial
\(\phi(u)=\langle T_u(u,u),u\rangle\) in direction \(w\). Symmetry in the three cubic slots gives
\[
 0=D\phi(u)[w]
  =\langle T_w(u,u),u\rangle+3\langle T_u(u,u),w\rangle
  =T_w(u,u,u).
\]
Cubic polarization yields \(T_w=0\) for every \(w\). Extend \(D\) by \(Db=0\). The entire decomposition then says \(J_w=C_{Dw}\).

For the reverse inclusion, if \(D^*=-D\), direct substitution gives, for any \(a,v\in V\),
\[
 Q_{C_a}(w\mapsto C_{Dw})(v)
   =5|v|^4Da+12|v|^2\langle Da,v\rangle v.                 \tag{6}
\]
Indeed, \(J_v(v,v)=|v|^2Dv\) and \(C_a(v,v)=2\langle a,v\rangle v+|v|^2a\). Substituting these into the three terms of (1), the coefficients of \(Dv\) cancel and skew-adjointness turns
\(\langle a,Dv\rangle\) into \(-\langle Da,v\rangle\), giving (6).
Taking \(a=b\) and \(Db=0\) proves the reverse inclusion in (3).

Consequently the kernel has dimension \(\binom{\dim V-1}{2}\). The argument also covers \(W=\{0\}\) and one-dimensional \(W\), where the skew-adjoint operator is zero.

## Injectivity for genuine symmetric second jets

Suppose \(A_{C_b}H=0\). By (3), for each \(w\) there is a skew-adjoint \(D_w\), with \(D_wb=0\), such that
\[
 H(w,l)=C_{D_wl}.
\]
The map \(z\mapsto C_z\) is injective. For example, \(C_z(z,z)=3|z|^2z\). Symmetry \(H(w,l)=H(l,w)\) therefore gives
\[
 D_wl=D_lw.
\]
For \(T(w,l,u)=\langle D_wl,u\rangle\), the first two slots are symmetric and the last two are skew. The cycle
\[
\begin{aligned}
 T(a,b,c)&=T(b,a,c)=-T(b,c,a)=-T(c,b,a)\\
        &=T(c,a,b)=T(a,c,b)=-T(a,b,c)
\end{aligned}
\]
forces \(T=0\). Hence every \(D_w=0\), so \(H=0\). This proves (4).

## The quadratic obstruction

Let \(J_w=C_{Dw}\) be a kernel vector. Taking \(a=Dw\) in (6) gives
\[
 R(J)_w(v)=5|v|^4D^2w+12|v|^2\langle D^2w,v\rangle v.     \tag{7}
\]

Suppose a symmetric \(H\) satisfies \(A_{C_b}H=-R(J)\). Since \(Db=0\), equation (7) gives \(R(J)_b=0\). Thus \(H_b\in\ker Q_{C_b}\). By (3), there is a skew-adjoint \(E\), with \(Eb=0\), such that
\[
 H(b,w)=C_{Ew}.
\]
Symmetry also gives \(H(w,b)=C_{Ew}\).

Evaluate the \(w\)-component of the equation at \(v=b\). Since \(Ew\perp b\),
\[
 (H_w)_b(b,b)=C_{Ew}(b,b)=Ew.
\]
Moreover \(C_b(b,b)=3b\) and \(C_b(b,Ew)=Ew\). The three terms of the quartic therefore give
\[
 Q_{C_b}(H_w)(b)=(2+15-12)Ew=5Ew.
\]
Since \(D^2w\perp b\), the right side of (7) at \(v=b\) is \(5D^2w\). Hence
\[
 E=-D^2.
\]
Taking the inner product with \(w\) gives
\[
 0=\langle Ew,w\rangle=-\langle D^2w,w\rangle=|Dw|^2.
\]
Thus \(D=0\) and \(J=0\). Replacing \(H\) by \(-H\) proves (5) with either sign convention for image membership.

## A neighborhood in the full space of cubic values

Give the finite-dimensional tensor spaces any fixed Euclidean norms. By (4), the Gram matrix \(A_{C_b}^*A_{C_b}\) is invertible. It remains invertible in a neighborhood of \(C_b\). On that neighborhood the orthogonal projection onto the orthogonal complement of the image is
\[
 \Pi_C=I-A_C(A_C^*A_C)^{-1}A_C^*,
\]
and depends continuously on \(C\).

Suppose no value neighborhood forced the derivative of every solution to vanish. There would be solution values \(C_i\to C_b\) with nonzero first derivatives. Normalize those derivatives to unit tensors \(J_i\) and pass to a convergent subsequence, with limit \(J\) of norm one. Equation (1) gives \(Q_{C_b}(J)=0\).

Equation (2), divided by the squared first-derivative norm, implies
\(\Pi_{C_i}R(J_i)=0\). Continuity gives \(\Pi_{C_b}R(J)=0\), or
\(R(J)\in\operatorname{im}A_{C_b}\). Property (5) forces \(J=0\), contradicting its unit norm.

Thus some neighborhood of \(C_b\) in the full cubic-tensor space forces derivative vanishing at every solution value in it.

## From one value to the connected domain

For the given solution, the set
\[
 Z=\{q\in\Omega:C(q)=C_b\}
\]
is nonempty and relatively closed. At each point of \(Z\), continuity places the field in the derivative-vanishing value neighborhood on a small spatial ball. The field is constant on that ball, so \(Z\) is also open. Connectedness gives \(Z=\Omega\).

## Exact verification and current formal scope

The proof above is dimension-free. Two executable exact-arithmetic checks accompany it.

- \`verify-pure-trace-kernel-coefficients.js\` reconstructs the quartic with freely variable first-jet coefficients in dimensions two through five. It checks all ninety-eight coefficient identities in the kernel calculation, including the successive zero-coefficient assumptions.
- \`verify-pure-trace-independent.js\` reconstructs the three-dimensional first-jet and symmetric-second-jet matrices on the full five-point coordinate grid. It verifies ranks \(29,60,61\), the explicit kernel and nonzero integer minors. The sixty second-jet columns represent symmetric derivative pairs. The final column is the actual \(-R(J)\).

Their receipts contain the complete results and selected rows. All arithmetic uses exact integers, and the polynomial-degree bounds justify the finite coefficient or grid checks. Lean formalization of this all-dimensional theorem remains pending.
