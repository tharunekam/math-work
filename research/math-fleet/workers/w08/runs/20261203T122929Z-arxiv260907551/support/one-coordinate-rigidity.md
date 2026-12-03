# Rigidity for smooth dependence on one fixed base coordinate

**Theorem.** Let \(u\) be a fixed unit vector in a finite-dimensional real Euclidean space, and suppose that a smooth symmetric cubic field \(K\) locally has the form \(C(t)\), \(t=\langle u,x\rangle\), with Euclidean identification of the cubic with a bilinear vector-valued product. If it satisfies equation (9.2) of Nielsen–Okamura at every point, then \(C\) is constant on each interval of definition. Thus the conjectured midpoint rigidity holds in this class with no restriction on the curve traced by the cubic or on the ambient dimension. [Primary source, §9](https://arxiv.org/html/2609.07551v2#S9)

Write a prime for differentiation in \(t\). Set \(h=su+y\), \(y\in H=u^\perp\), and abbreviate \(v=C(h,h),\,w=C'(h,h),\,v_0=\langle u,v\rangle\). Since \(D_aK=\langle u,a\rangle C'\), the source equation is

\[
2s C(h,w)+5v_0 w-4s C'(h,v)=0. \tag{1}
\]

Write the four blocks of \(C\) as \(A=C(u,u,u)\), \(\langle a,y\rangle=C(u,u,y)\), \(S(y,z)=C(u,y,z)\), and the cubic \(B=C|_{H^3}\). The letters \(C\) and \(B\) also denote their products, with the intended interpretation determined by the number of arguments.

## The block with a single \(u\)

If \(S\ne0\), the constant coefficient of (1) in \(s\) gives \(S(y,y)C'(y,y)=0\) for all \(y\). Polynomial cancellation yields \(C'(y,y)=0\), so \(S'=0\) and \(B'=0\). Now \(w=2s\langle a',y\rangle u+O(s^2)\) and \(C'(y,C(y,y))=S(y,y)\langle a',y\rangle u\). The coefficient of \(s\) in (1) yields \(6S(y,y)\langle a',y\rangle u=0\), hence \(a'=0\). The remaining derivative is \(A'u^3\), and (1) becomes

\[
A's^2\big(2s C(h,u)+v_0u\big)=0 .
\]

The coefficient of \(s^2\) gives \(A'S(y,y)u=0\), hence \(C'=0\). This step applies at a single point. Suppose now that \(C'\ne0\) somewhere. It is nonzero on an open interval \(I\), where necessarily \(S=S'=0\).

## Remaining block identities

Set \(k=\langle a,y\rangle\), \(k'=\langle a',y\rangle\), \(v_B=B(y,y)\), \(w_B=B'(y,y)\), \(L_y=B(y,\cdot)\), and \(L'_y=B'(y,\cdot)\). For \(S=S'=0\),

\[
v_0=As^2+2sk,\quad v_H=as^2+v_B,\qquad
w_0=A's^2+2sk',\quad w_H=a's^2+w_B.
\]

In the \(u\) component of (1) divided by \(s^2\), the coefficients of \(s^2,s\) are

\[
3AA'-2\langle a,a'\rangle=0,\qquad
10A\,a'+4A'a=0. \tag{2}
\]

In the \(H\) component divided by \(s\), the coefficients of \(s^3,s^2,s,1\) are

\[
\begin{aligned}
2A'a+Aa'&=0,\\
2a k'+L_y a'+k a'-2L'_y a&=0,\\
5A w_B&=0,\\
L_y w_B-2L'_y v_B+5k w_B&=0.
\end{aligned} \tag{3}
\]

The component divisions simplify polynomial identities. For example the full \(H\) component before division is \(2s(sa w_0+L_y w_H)+5v_0w_H-4s(sa'v_0+L'_yv_H)\).

If \(A\ne0\), the two vector identities involving \(A,A'\) imply \(a'=0\) by elimination, and (2) gives \(A'=0\). The third line of (3) then gives \(B'=0\). Thus \(C'=0\), a contradiction. It follows that \(A=A'=0\) on \(I\). Equation (2) makes \(|a|^2\) constant there. The second line of (3) says that \(2a\otimes a'+a'\otimes a\) is self-adjoint, since \(L_y a'=L_{a'}y\) and \(L'_y a=L'_a y\). Its skew part shows \(a\wedge a'=0\). If \(a\ne0\), the norm condition gives \(a'=0\). If the constant norm vanishes, \(a'=0\) as well. Equation (3) now gives \(L'_a=0\).

Write \(F'(y)=\langle w_B,y\rangle\). Pairing the last line of (3) with \(y\) gives \(\langle v_B,w_B\rangle=5k F'(y)\). Differentiating this polynomial identity in \(y\) gives

\[
2L_yw_B+2L'_yv_B=5aF'(y)+15k w_B.
\]

Eliminating \(L_y w_B\) with (3) yields

\[
L'_y v_B=\tfrac56 aF'(y)+\tfrac{25}6 k w_B. \tag{4}
\]

Since \(L'_a=0\), pairing the left side and the last term with \(a\) gives zero. If \(a\ne0\), this forces \(F'\) to vanish, hence \(B'=0\) by polarization. The contradiction leaves \(a=0\) throughout \(I\).

## Fixed-direction matrix argument when \(a=0\)

Equations (3) and (4) now give \(L'_y v_B=L_y w_B=0\). Differentiating the latter in \(y\) gives

\[
L_{w_B}+2 L_yL'_y=0.
\]

Thus \(L_yL'_y\) is self-adjoint and \(L_y\) commutes with \(L'_y\). For fixed \(y\), set \(M(t)=L_y(t)\). The equation \(L_y w_B=0\) is \(M M' y=0\).

On every interval where \(\operatorname{rank}M\) is constant, \(M'\) annihilates \(\ker M\). To see this at a point \(t_0\), the kernel has a differentiable local frame by the constant rank condition. Differentiating \(M(t)z(t)=0\) gives \(M'z\in\operatorname{im}M\) at \(t_0\). Commutation also gives \(M'z\in\ker M\). Self-adjointness makes this intersection zero. Now \(M'y\in\ker M\), and \(M'y\) is orthogonal to \(\ker M\) because \(M'\) is self-adjoint and annihilates that kernel. Thus \(M'y=0\).

For this fixed \(y\), the set of points at which \(\operatorname{rank}M\) is locally constant is dense in \(I\). Indeed, on any open subinterval take a point of maximum attained rank there. A nonzero minor shows that the maximum persists on a neighborhood (the zero maximum is immediate). Hence continuity gives \(M'y=0\) throughout \(I\). This argument works individually for every \(y\) and requires no common dense set across different directions. Polarization of \(B'(y,y)=M'y=0\) yields \(B'=0\), contradicting the choice of \(I\). Therefore \(C'=0\) everywhere.

The fixed direction \(u\) is essential to the argument that \(S'=0\) on the interval of variation. A general field whose differential has rank one may have a variable direction in its base slot.
