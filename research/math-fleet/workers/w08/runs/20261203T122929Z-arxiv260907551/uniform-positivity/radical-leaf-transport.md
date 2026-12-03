# Exact transport of the gradient norm along a radical leaf

Work on a constant support-rank stratum of a solution of the quartic equation. Write $W=\operatorname{span}K(V,V)$ and $U=W^\perp$ for its radical, and restrict $C=K$ to $W$. The previous moving-support reduction in `scout-research/next-after-mobius/source-review/arxiv260907551.md` proves that radical leaves are affine, that $W$ is fixed along each such leaf, and that for a leafwise constant radical vector $u$ the normal shape $M y=N_y^*u$, acting on $W$, satisfies

$$M_t=M_0(I-tM_0)^{-1},\qquad 5\langle M_t k,k\rangle=D_{M_ty}P_t(y),\qquad k=C(t)(y,y),\quad P_t(y)=|k|^2.$$

The parameterized line is $x+tu$. The shape equation by itself contains no derivative of $C$ in this parameter. The tangential component of the *same* quartic supplies that derivative. In particular, along the original leaf and its analytic continuation described below,

$$\boxed{P_t(y)=P_0((I-tM_0)^{-2}y).}$$

## Derivation and continuation

Write $A=C'(t)$ on the fixed Euclidean space $W$, $L_y=C(y,\cdot)$, and $m=M_ty$. At a fixed point the coefficient of $s$ in the $W$ component of $E(y+s u)=0$ reads

$$2L_y A(y,y)-4 A(y,k)+4 L_y^2 m+10 L_y M_t k -4 C(k,m)=0. \tag{1}$$

Indeed, the $W$ component of $(D_{y+su}K)(y+su,y+su)$ at order $s$ is $A(y,y)+2C(y,m)$. The order-$s$ term of $(D_k K)(y+su,y+su)$ is $2C(y,M_t k)$. The order-$s$ term of $(D_{y+su}K)(y+su,k)$ is $A(y,k)+C(k,m)$. These identities use $N_u=0$ along the leaf.

Pairing (1) with $y$, the $L_y^2m$ and $C(k,m)$ terms cancel. The remaining identity is $\langle k,A(y,y)\rangle=5\langle k,M_t k\rangle$. Consequently $\partial_t P_t=2D_{M_ty}P_t$. Direct characteristic integration gives the boxed formula, since $G_t=(I-tM_0)^{-2}$ satisfies $G'_t=2G_tM_t$ and $G_0=I$.

The formulas extend along the entire component of $\{t:\det(I-tM_0)\ne0\}$ containing zero, even for an original field given only on a small open ball. This continuation concerns the finite-dimensional cubic/shape system, not the spatial field. For a full-support $C$ on $W$, the linear map $A\mapsto 2L_y A(y,y)-4A(y,k)$ in (1) is injective on symmetric cubics. This is the fixed-support transverse lemma in the preceding source review. One alternative direct verification is to pair its zero with $y$, differentiate $\langle k,A(y,y)\rangle=0$ in $y$ and eliminate the original equation, obtaining $L_y A(y,y)=A(y,k)=0$. The argument in `../affine/codazzi-gram-independent.md` with the corresponding factor 2 in the derivative gives $C(A(y,y),\cdot)=0$: differentiate $L_y A(y,y)=0$ to get $L_{A(y,y)}=-2L_y A_y$, hence $[L_y,A_y]=0$, so $C(A(y,y),A(y,y))=0$. Its velocity derivative gives $L_{A(y,y)}A_y=0$, then $L_y A_y^2=0$, hence $L_y A_y=0$ by self-adjointness of $A_y$. Full support gives $A(y,y)=0$.

Thus a left inverse, obtained from the Euclidean normal equations, makes (1) an analytic ODE for $C$ wherever it has full support. The original solution is analytic along this line by uniqueness. The full identities (1) and the shape equation hold on the maximal such continuation by the identity theorem, since they hold initially. At a finite parameter where $G_t$ is nonsingular, the boxed formula bounds $C(t)$ (polarization and finite dimensionality). Every subsequential limit has full support because $P_0\circ G_t$ has no constant direction. Indeed a translation-constant direction of $|C(y,y)|^2$ satisfies $C(a,a)=C(a,y)=0$ by comparing the fourth and second coefficients along $y+sa$. The limits therefore lie in a compact subset of the ODE domain. Standard ODE continuation proves the assertion.

## A semisimple real pole cannot be reached

Suppose $1/\lambda$ is a finite boundary point of the nonsingular parameter component, and its real eigenvalue $\lambda\ne0$ of $M_0$ is semisimple. The spectral projection $P$ for this eigenvalue can be oblique. Write $E=\operatorname{im}P$, $H=\ker P$, and $r=1-t\lambda$. Then

$$G_t=r^{-2}P+B_t(I-P),\quad B_t|_H\longrightarrow B_*\in GL(H),\qquad rM_t\longrightarrow\lambda P.$$

If $C_0(E,E)\ne0$, boundedness of the symmetric cubics $r^4 C(t)$ follows from their squared gradient norms, which converge to $P_0(Py)$. Select a convergent subsequence with limit $C_*$, $k_*=C_*(y,y)$ and squared norm $P_*(y)=P_0(Py)\not\equiv0$. Constancy of this norm polynomial along $H$ puts $H$ in the radical of $C_*$. In particular $k_*\in H^\perp=\operatorname{im}P^T$ and $P^T k_*=k_*$. Passing to the shape equation for the rescaled cubics and the rescaled shapes gives

$$4P_*(y)=D_{P y}P_*(y)=5\langle k_*,P k_*\rangle=5P_*(y),$$

an impossibility. This argument uses no orthogonality of the spectral splitting.

If $C_0(E,E)=0$, full support implies $C_0(E,H)\ne0$. Now $r^2 C(t)$ is bounded and the limiting squared gradient norm is $4|C_0(Py,B_*(I-P)y)|^2$. This is nonzero and vanishes on both $E$ and $H$. A symmetric cubic whose squared gradient norm vanishes on both complementary subspaces satisfies $C_*(E,E,W)=C_*(H,H,W)=0$ by positivity and polarization, hence vanishes on all of $W^3$. This contradicts the nonzero limiting polynomial. Thus a semisimple real pole is impossible in either case.

In particular a real-diagonalizable shape with only real spectrum is zero. This gives a dimension-independent fixed-support conclusion whenever all shapes on the stratum are self-adjoint, or more generally diagonalizable over the reals. The prior gradient-regularity and rank-two hypotheses are unnecessary for this conclusion.

## An invertible shape without a real pole is impossible

If $M_0$ is invertible and either nonsingular parameter ray continues to infinity, then $-tM_t\to I$. Taking any sequence on that ray, normalize $C(t)$ to unit tensor norm and extract a convergent subsequence with a nonzero limit. The shape equation for the limit and $I$ gives $4P=5P$, impossible for a nonzero real cubic. In particular there is no invertible shape with exclusively nonreal spectrum.

These results do not exclude a nonsemisimple finite boundary pole, a nontrivial nilpotent shape, or every singular shape with nonreal spectrum. Nor do they treat exceptional fields of full support, in which there is no radical leaf to follow.

## Every individual normal shape is zero

There is a stronger result on an unbounded nonsingular parameter ray. Assume $K=\ker M_0$ is orthogonal to $E=\operatorname{im} M_0$ and $M_0\ne0$. Then $M_0$ restricts to an invertible map on $E$, and $E\ne0$. Replacing $u$ by $-u$ if necessary, take the unbounded ray in the positive direction. Write $\Pi$ for the orthogonal projection onto $E$. Then $-tM_t\to\Pi$, and for all sufficiently large $t$ the symmetric part of $M_t|_E$ is negative definite. $M_t$ vanishes on $K$ and preserves $E$. The shape identity applied at $w\in K$ implies $C_t(w,w)\in K$. By polarization and the symmetry of the cubic, $C_t(K,K)\subset K$ and $C_t(K,E)\subset E$.

Put $B_t=(I-tM_0)^2$ and $Q_t(x,y)=C_t(B_t x,B_t y)$. The squared norm of $Q_t(x,x)$ equals $P_0(x)$, so this entire family is bounded by polarization. Choose a convergent subsequence with limit $Q_*$. For $w\in K$ and $v,z\in E$,

$$\langle Q_t(w,v),z\rangle=\langle Q_t(v,B_t^{-1}z),w\rangle=O(t^{-2}).$$

Here $B_t w=w$ and $B_t^{-1}|_E=O(t^{-2})$. Since $Q_t(w,v)\in E$, this shows $Q_*(K,E)=0$. Write $a=Q_*|_{K\times K}$ and $d=Q_*|_{E\times E}$, so $a$ takes values in $K$. The original shape equation at $B_t x$ is

$$D_{M_t x}P_0(x)=5\langle Q_t(x,x),M_tQ_t(x,x)\rangle,$$

a consequence of $B_tM_t=M_tB_t$. Multiplying by $-t$ gives at the limit

$$D_v P_0(w+v)=5|\Pi d(v,v)|^2.$$

Evaluating this at $w+sv$ for variable $s$ proves $P_0(w+v)=P_0(w)+P_0(v)$. Comparison with $P_0(w+v)=|a(w,w)+d(v,v)|^2$ shows $a(w,w)\perp d(v,v)$. The map $a$ has full support on $K$: the trilinear tensor $\langle a(w_1,w_2),w_3\rangle$ is symmetric since $B_t|_K=I$, and any vector orthogonal to its image would be its radical. The displayed split norm would then have a constant direction on the entire space, contrary to full support of $C_0$. Consequently $d(v,v)\in E$. The limiting shape identity at $v$ now gives $4|d(v,v)|^2=5|d(v,v)|^2$. Thus $d=0$ and $P_0$ is constant along $E$, again impossible. This excludes all nonzero shapes with the stated orthogonal kernel-image splitting and an unbounded nonsingular parameter ray.

A normal real shape has the orthogonal splitting, and its nonzero real eigenvalues, if any, are semisimple. If such an eigenvalue exists, on some parameter ray a first real pole is reached and the preceding pole argument applies. If none exists, the full real parameter axis is nonsingular. Thus **any individual normal shape must vanish**. This statement does not assume all nearby shapes are normal. A singular or nilpotent nonnormal shape without orthogonal kernel-image splitting is still unresolved.

## The cubic spectral norm is constant along a radical leaf

The later observation below subsumes all nonzero real poles (including nonsemisimple ones) and all nilpotent shapes, and greatly shortens the real-spectrum case. Let

$$s(t)=\max_{|e|=1} C_t(e,e,e).$$

This is the supremum of the absolute value as well, by oddness, and is positive on the full-support continuation. At any maximizer, the constrained critical point equation is $C_t(e,e)=s(t)e$. Consequently $D_{M_te}P_t(e)=4s(t)^2\langle M_t e,e\rangle$. The shape equation gives the same expression with factor five, hence $\langle M_t e,e\rangle=0$. Pairing (1) with $e$ as before shows $s(t) A(e,e,e)=0$. Thus **every** maximizing unit vector has zero partial time derivative of its cubic value. This implies $s'(t)=0$ even at points with multiple maximizers. To see this, bound each one-sided difference quotient of the maximum using an old maximizer and a maximizing vector at the neighboring parameter. All limiting maximizing vectors are maximizers at the original parameter by compactness, and the partial time derivatives converge uniformly in the sphere variable. The two bounds both tend to zero.

The spectral norm $s$ is a norm on the finite-dimensional space of real symmetric cubics, by polarization. Its constancy bounds the tensor $C_t$ on its entire nonsingular parameter interval. In turn $P_t=P_0\circ G_t$ gives a uniform bound on the bilinear maps $C_0(G_t\cdot,G_t\cdot)$ by polarization, since their values on unit diagonal arguments have norm bounded by a fixed constant.

* At any finite boundary point $t_*$, $B_t=G_t^{-1}=(I-tM_0)^2$ stays bounded. Thus the bilinear maps $(y,w)\mapsto C_0(G_t y,w)=C_0(G_t y,G_t B_t w)$ stay bounded. Full support makes $v\mapsto C_0(v,\cdot)$ injective, so $G_t$ stays bounded. This contradicts a real pole: for a real eigenvector of eigenvalue $1/t_*$, $G_t$ acts by $(1-t/t_*)^{-2}$. Hence **no shape can have a nonzero real eigenvalue**, without any semisimplicity assumption. Indeed if any nonzero real eigenvalue exists, at least one real pole bounds the component containing $0$.
* For a nilpotent $M_0$, $G_t$ is polynomial on the entire real line. Each vector polynomial $C_0(G_t y,G_t y)$ is bounded, hence constant. Differentiation at $t=0$ yields $C_0(y,M_0 y)=0$. Polarization gives $C_0(M_0x,y,z)+C_0(x,M_0y,z)=0$ for every triple. Cycling the three arguments gives the corresponding three pairwise sums among $C_0(M_0x,y,z)$, $C_0(x,M_0y,z)$ and $C_0(x,y,M_0z)$, hence all three vanish. Full support forces $M_0=0$. In particular every individual rank-one shape is zero, whether semisimple or nilpotent.
* If $M_0$ is invertible and has no nonzero real eigenvalues, $G_t\to0$ as $t\to\infty$. The transport formula then gives $C_t\to0$, contradicting positive constant $s$. Hence **every shape is singular**. Combined with the preceding facts, a potential nonzero shape must have both zero and nonreal eigenvalues and fail the orthogonal kernel-image criterion above.

All three conclusions apply to each individual radical direction at each constant-rank point. They do not require an a priori complete radical leaf of the original spatial field.

## The zero eigenvalue of every shape is semisimple

Suppose the nonzero spectrum has no real eigenvalue, as proved above. The nonsingular continuation now covers all real $t$. Write $W=N\oplus E$ as an algebraic direct sum, where $N$ is the generalized zero space and the restriction of $M=M_0$ to $E$ is invertible. Orthogonality of this splitting is unnecessary. On $E$, $G_t=O(t^{-2})$ as $t\to+\infty$. For $n,n'\in N$ the vector polynomial $C_0(G_t n,G_t n')$ is bounded by spectral-norm constancy and therefore equals $C_0(n,n')$. Comparing its linear and quadratic coefficients gives

$$C_0(Mn,n')+C_0(n,Mn')=0,\qquad C_0(M^2N,N)=C_0(MN,MN)=0.$$

Indeed the quadratic coefficient is $3C_0(M^2n,n')+4C_0(Mn,Mn')+3C_0(n,M^2n')$; the linear identity makes the first and third terms equal and the middle contraction their negative. Pairing the linear identity with $n''\in N$ and cycling the three $N$ arguments further yields $C_0(MN,N,N)=0$ as a scalar trilinear identity (the remaining output in the vector identity above was unrestricted). These conclusions hold after any translation of the parameter origin because the Riccati identity and transport restart there. The spaces $N,E$ and $M_tN=MN$ are independent of $t$.

For any $e\in\ker M$ with $C_0(e,e)=0$, $G_te=e$ gives $C_t(e,e)=0$. Put $L_e(t)=C_t(e,\cdot)$. Expansion of $P_t(y+se)=P_0(G_t y+s e)$ at degree two in $s$ gives

$$L_e(t)^2=G_t^T L_e(0)^2 G_t.$$

The degree-two coefficient in the shape equation at $e+s y$, using $M_t e=C_t(e,e)=0$, gives

$$2\langle L_e M_t y,L_e y\rangle=5\langle L_e y,M_t L_e y\rangle.$$

On summing over an orthonormal basis for $y$, the two traces inside the factors 2 and 5 are equal by cyclicity and self-adjointness of $L_e$. Hence $\operatorname{tr}(M_t L_e(t)^2)=0$. Since $G'_t=2G_t M_t$, differentiating the transported square proves that $\operatorname{tr} L_e(t)^2=\|L_e(0)G_t\|_{HS}^2$ is constant.

If the largest nilpotent block on $N$ has size $r\ge3$, take a nonzero $e\in M^{r-1}N\subset M^2N$. Then $L_e(0)N=0$ and $C_0(e,e)=0$. Therefore $L_e(0)G_t\to0$, because $G_t$ vanishes in the limit on its complementary space $E$. Constancy of the trace gives $L_e(0)=0$, contrary to full support.

If $r=2$, take nonzero $e\in MN$. Now $L_e(0)MN=0$ and $C_t(e,N,N)=0$ for every $t$. On $N$, $G_t=I+2tM$, whereas on $E$ it is $O(t^{-2})$. Boundedness on $N$ as above and the explicit cross-term estimate give

$$C_0(G_t(n+v),G_t(n+v))\longrightarrow C_0(n,n)\qquad(n\in N,\ v\in E).$$

Choose a subsequential tensor limit $C_*$ of $C_t$, which exists by the uniform spectral bound. The limiting squared gradient norm is constant along $E$, so $E$ is in the radical of $C_*$. Thus $C_*(e,n)$ is orthogonal to $E$ for all $n\in N$, and also orthogonal to $N$ by $C_t(e,N,N)=0$. It vanishes. By the square transport, $|C_t(e,n)|=|L_e(0)G_t n|=|L_e(0)n|$, as $L_e(0)MN=0$. The preceding limit proves $L_e(0)N=0$. Once again $L_e(0)G_t\to0$, and the constant trace gives $L_e(0)=0$, a contradiction.

The only remaining potentially nonzero shapes have a semisimple zero eigenvalue and an invertible nonreal-spectral part with kernel and image obliquely complementary. General constancy of support, and rigidity at full-support exceptional cubics, remain unproved here.
