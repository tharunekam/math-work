# Normal slots and solutions of the frozen quartic

Fix a symmetric cubic \(C\) on a finite-dimensional real Euclidean space \(E\). Its radical is \(N=\{n:C(n,\cdot)=0\}\) and its active space is \(U=N^\perp=\operatorname{span}\{C(u,u):u\in U\}\). Write \(Q_C(J)\) for JD Jones's fourth midpoint symbol as defined in *RankOneSymbol.md*.

**Theorem.** Any first derivative \(J\) satisfying \(Q_C(J)=0\) vanishes in all components with exactly three normal indices among its derivative slot and its three cubic slots. The four-normal components are unconstrained and independent. In particular any smooth solution of the constant-coefficient system \(Q_C(DH)=0\) is locally the sum of a polynomial \(P\) with \(P|_{N^3}=0\), and an arbitrary \(\operatorname{Sym}^3N^*\)-valued function of the normal coordinates alone. The polynomial satisfies \(Q_C(DP)=0\) and has degree at most
\[
 \dim\operatorname{Sym}^3 E^*-\dim\operatorname{Sym}^3 N^*-1
\]
when \(U\ne0\). A connected product domain permits a single such decomposition globally. For \(U=0\), the equation imposes no conditions.

## The third normal slot

Here \(J_x(a,b,c)\) is the scalar trilinear evaluation and \(J_x(a,b)\) its metric vector. For \(n,n'\in N\), \(u\in U\), put \(v=n+t u\), so \(C(v,v)=t^2 C(u,u)\). The linear coefficient of the vector equation is simply \(2 C(u,J_n(n,n))=0\). Since \(u\) can range over all of \(U\), it follows that \(J_n(n,n)\in N\).

Pair the coefficient of \(t^2\) with \(n'\). The first term in \(Q_C\) has values in \(U\) and drops out, leaving
\[
 5 J_{C(u,u)}(n,n,n')=4J_n(n,C(u,u),n').
\]
At \(n'=n\) the right-hand side vanishes by the preceding paragraph. By polarization in \(n\) and the spanning property of the values \(C(u,u)\), we obtain \(J_a|_{N^3}=0\) for every \(a\in U\). It follows in turn that \(J_n(n,a,n')=0\) for every such \(a\). For fixed \(a\), \(B(n,m,l)=J_n(a,m,l)\) is symmetric in \(m,l\) and alternating in \(n,m\) by polarization. Interchanging adjacent entries around a full cycle yields \(B=-B\), so \(B=0\). These are exactly the two possible positions of the one active slot. This argument is pointwise and allows changes in flattening rank in a nonlinear field.

Conversely a jet with derivative in \(N^*\) and values in \(\operatorname{Sym}^3N^*\) gives zero in each of the three terms, since each expression includes either \(C\) paired with a normal vector or a normal tensor paired with \(C(v,v)\in U\).

## A polynomial and an arbitrary normal field

Decompose \(H=H_0+H_N\) by orthogonally projecting its cubic values onto \(\operatorname{Sym}^3 N^*\), extended by zero in the active directions. The first block identity proves \(D_uH_N=0\) for \(u\in U\), so on a product neighborhood \(H_N\) depends only on \(P_N x\). Its derivative is four-normal and satisfies the frozen equation by itself. Thus \(H_0\) is a solution taking values in the fixed space \(V_0=\{D:D|_{N^3}=0\}\).

By *ComplexCharacteristics.md* the symbol restricted to \((V_0)_{\mathbb C}\) is injective at each nonzero complex covector, because every complex rank-one kernel cubic would be supported on \(N\) and would vanish on \(N^3\). If \(k=\dim V_0>0\), the maximal-minor argument of that paper kills the full homogeneous symbol of order \(k\). The coefficients in the present equation are constant. Repeated differentiation consequently gives \(D^k H_0=0\) at every point, with no lower-order terms. Hence \(H_0\) is a polynomial of degree at most \(k-1\). Polynomial expressions agree wherever their domains overlap, and thus give a single polynomial on any connected open domain. The normal field factors globally through the projection whenever its active fibers are connected, in particular on connected product domains. Conversely any such polynomial solution and any such normal field give a solution by addition.

## Which free normal modes can occur in the derivative of an actual field

The frozen operator permits arbitrary four-normal modes. For an actual \(C^1\) nonlinear quartic field its derivative has none at any point, including a rank-jump point. Fix \(p\), put \(B=C(p)\), \(J=DC(p)\), and take \(n\in N=\operatorname{rad}B\). For every \(w\in E\) and small \(t\ne0\),
\[
 Q_{(C(p+tw)-B)/t}(DC(p+tw))(n)=0,
\]
because \(Q_B(S)(n)=0\) for every tensor \(S\). Differentiability and continuity of \(DC\) imply
\[
 Q_{J_w}(J)(n)=0 .
\]
For \(w,n,n'\in N\), the three-normal identities above ensure \(J_w(n,n')\in N\). Consequently, when \(w,n\in N\), the entire last vector equation is the linear-field obstruction on the smaller Euclidean space \(N\), with jet
\(J^N_w(n_1,n_2,n_3)=J_w(n_1,n_2,n_3)\).
The all-dimensional W100 linear-field theorem forces \(J^N=0\). This step uses no second derivative.

Combining the four-normal and three-normal conclusions gives \(J_w|_{N^3}=0\) for every \(w\in E\), even where local sections of the radical would not exist. In particular \(DC(p)\) never has rank one: if it did, the real rank-one theorem would put all four of its slots in \(N\), forcing it to vanish. For a smooth field of derivative rank at most one this gives constancy directly, and the pointwise assertion applies also when higher-rank derivatives occur nearby.

[Linear-field theorem and symbolic controls](../LinearFieldZero.md)

## Finite contact with a constant, including rank changes

Let a smooth solution of the nonlinear fourth equation have value \(C_*\) at \(p\), and let \(H_j(x)\) be the first nonzero homogeneous term of its Taylor expansion about this constant value. The first nonzero differentiated term of the equation is \(Q_{C_*}(DH_j)=0\). If \(j\ge k=\dim V_0\), the polynomial part of the frozen classification vanishes by homogeneity, and \(H_j\) takes values entirely in \(\operatorname{Sym}^3N^*\) and depends only on the normal variables. If \(k=0\), this already holds directly.

At order \(2j-1\), the nonlinear Taylor identity consists of \(Q_{C_*}(DH_{2j})+Q_{H_j}(DH_j)=0\), allowing a zero \(H_{2j}\). For \(v\in N\) the base term is zero as a vector for every derivative tensor, because \(C_*(v,\cdot)=0\). Taking also \(x\in N\) gives the standalone quartic for the ordinary homogeneous polynomial field \(H_j\) on \(N\). The W100 homogeneous-degree theorem proves that a nonzero homogeneous polynomial solution has degree at most three. Thus
\[
 j\le \max(3,k-1).
\]
This is an order-of-contact alternative for smooth fields. If every derivative through that bound vanishes, the field is flat about \(C_*\) at \(p\). For a real analytic solution this forces constancy on the connected domain. This conclusion allows the flattening rank to change near \(p\). [Homogeneous degree theorem](../HomogeneousDegree.md)

## The moving support plane in normal directions

For a \(C^1\) solution of the nonlinear quartic equation on an open patch of constant flattening rank, let \(P(x)\) be the orthogonal projection onto the active space. Then
\[
 DP(x)[n]=0\qquad\text{for all }n\in\ker P(x).
\]
To see this at a fixed point, differentiate \(C(u,n,n')=0\) along local radical sections. Each term differentiating either section retains another radical input, so \(J_w(u,n,n')=0\) for every \(w,u\). Now pair the \(t^3\) coefficient at \(v=n+t u\) with \(n'\). Its equation is
\[
 10J_{C(u,u)}(n,u,n')-4J_u(n,C(u,u),n')-4J_n(u,C(u,u),n')=0.
\]
The first two terms vanish because each has two normal arguments. Along a radical section through \(n'\), differentiating \(C(u,u',n')=0\) gives \(J_n(u,u',n')=C(w,u,u')\) for a uniquely determined \(w=DP[n]\,n'\in U\). The remaining term therefore implies \(C(w,u,C(u,u))=0\) for all \(u\in U\). This is one quarter of the directional derivative along \(w\) of \(\|C(u,u)\|^2\). The quartic norm is consequently constant on every line \(u+s w\). A bounded vector-valued polynomial \(C(u+s w,u+s w)\) on the entire real line is constant, giving \(C(u,w)=0\) for every \(u\). Thus \(w=0\). Since the differential of an orthogonal projector is self-adjoint and has only off-diagonal blocks between its range and kernel, vanishing on \(N\) gives \(DP[n]=0\). In particular the local integral leaves of the normal distribution are open parts of affine planes. The earlier W100 moving-support arguments study the additional derivatives in active directions.

The companion finite-field replay calculates the three-normal and four-normal blocks directly from the original symbol in five examples, including \(xyz\), pure trace, and active binary cubics with several independent normals. All 116 tested three-normal columns are independent within their respective examples, and every tested four-normal column is identically zero. These calculations are cross-checks of the general real argument. Full Lean formalization is pending.

[Complex characteristic and finite-type theorem](ComplexCharacteristics.md) · [Real rank-one symbol](RankOneSymbol.md)
