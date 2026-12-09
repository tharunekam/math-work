# Real characteristics of the quartic midpoint system

Let $V$ be a real finite-dimensional Euclidean space and $C,D$ symmetric cubics. Use the same letters for their vector-valued products. For a unit vector $e$, the rank-one derivative array $J_l=\langle e,l\rangle D$ is the principal-symbol test for spatial covector $e^\flat$.

**Theorem.** If $D\ne0$ and $P_C(e^\flat\otimes D)=0$, then $C(e,\cdot,\cdot)=0$. Furthermore, for every $v$ the self-adjoint multiplication operators $C_v$ and $D_v$ commute, and $C_vD_v v=0$. In particular the necessary first-order system is overdetermined elliptic over the real covectors whenever the flattening of $C$ is injective.

**Consequence.** On a connected open domain of any dimension, every smooth solution of the quartic midpoint PDE with spatial derivative of rank at most one everywhere is constant. Thus a genuinely nonconstant smooth solution, if one exists, must have spatial rank at least two somewhere. This applies to arbitrary scalar dependence $C(x)=\gamma(f(x))$ with a varying gradient direction.

## The characteristic computation

Put $W=e^\perp$, write $h=s e+v$, and abbreviate $k=C(h,h)$, $u=D(h,h)$. The vector equation is

$$
2s C(h,u)+5\langle k,e\rangle u-4s D(h,k)=0. \tag{1}
$$

Let $q(v)=C(e,v,v)$ on $W$. At $s=0$ equation (1) says $q(v)D(v,v)=0$. If $q$ is a nonzero polynomial, the polynomial identity implies $D(v,v)=0$ on $W$. Thus the only possibly nonzero components of $D$ are $\alpha=D(e,e,e)$ and $\beta=D(e,e,\cdot)|_W$. In the $e$ component of (1), the coefficient of $s$ is $6q(v)\beta(v)$. This gives $\beta=0$. The coefficient of $s^2$ is then $\alpha q(v)$, giving $\alpha=0$, contrary to $D\ne0$.

Consequently $q=0$. Write $C=(a,b,0,T)$ and $D=(\alpha,\beta,H,U)$ in the order of three, two, one and zero occurrences of $e$. Here $a,\alpha$ are real, $b,\beta$ are identified with vectors in $W$, $H$ is a symmetric form on $W$, and $T,U$ are symmetric cubics on $W$. With $b_v=\langle b,v\rangle$ and $\beta_v=\langle\beta,v\rangle$,

$$
\begin{aligned}
 k_e&=s(as+2b_v), & k_W&=s^2b+T(v,v),\\
 u_e&=\alpha s^2+2s\beta_v+H(v,v), & u_W&=s^2\beta+2sHv+U(v,v).
\end{aligned}
$$

Divide (1) polynomially by $s$. The $s^3,s^2$ scalar rows and the $s^3,s^2$ vector rows respectively give
$$
\begin{aligned}
3a\alpha-2\langle b,\beta\rangle&=0,& 10a\beta+4\alpha b&=0,\\
2\alpha b+a\beta-4Hb&=0,&
4\beta_v b+2b_v\beta+2T(v,\beta)+6aHv-4U(v,b)&=0 .
\end{aligned}
$$
The last equation is an equality of operators applied to $v$. Taking its skew part yields $b\otimes\beta=\beta\otimes b$. If $a\ne0$, the first two equations imply $(15a^2+4\|b\|^2)\alpha=0$ and then $\beta=0$. If $a=0$ and $b\ne0$, they give $\alpha=0$ and $\beta\perp b$, and the skew equation gives $\beta=0$.

Assume $(a,b)\ne(0,0)$. With $\alpha=\beta=0$, the displayed rows and the scalar $s^1$ row give $Hb=0$, $U_b=\tfrac32 aH$, and $7aH(v,v)+2\langle b,U(v,v)\rangle=0$. Hence $10aH=0$. The vector $s^1$ row is
$$
2 H(v,v)b+4T(v,Hv)+5aU(v,v)+12b_v Hv-4H T(v,v)=0.
$$
If $a\ne0$, this gives $H=U=0$. If $a=0,b\ne0$, take its inner product with $v$. The two $T$-terms cancel and $14b_vH(v,v)=0$, so $H=0$. It remains to eliminate $U$ in this case.

We have $U_b=0$. Put $W'=W\cap b^\perp$ and $A=\operatorname{proj}_{W'}T_b|_{W'}$, a self-adjoint operator. The constant vector row is
$$
T(v,U(v,v))+5b_v U(v,v)-2U(v,T(v,v))=0 .
$$
At $v=w\in W'$ its inner product with $b$ gives $\langle Aw,U(w,w)\rangle=0$. The coefficient linear in $t$ at $v=w+t b$, projected onto $W'$, gives
$$
(A+5\|b\|^2 I)U(w,w)=4U(w,Aw).
$$
In an orthonormal eigenbasis of $A$, polarization shows that every nonzero symmetric coefficient $U_{ijk}$ satisfies $\lambda_i+5\|b\|^2=2(\lambda_j+\lambda_k)$ and its permutations. Thus all three eigenvalues are $5\|b\|^2/3$. It follows that $\langle Aw,U(w,w)\rangle=(5\|b\|^2/3)U(w,w,w)$. The left side vanishes, so polarization gives $U=0$. We have reached $D=0$ whenever $(a,b)\ne(0,0)$. Thus $a=b=q=0$, precisely $C(e,\cdot,\cdot)=0$.

Dropping the zero $\langle k,e\rangle$ term of (1) and canceling its common $s$ factor now gives $C(v,D(v,v))=2D(v,C(v,v))$ for every $v\in V$. Pairing with $v$ gives $\langle C(v,v),D(v,v)\rangle=0$. Differentiating this last cubic-pair identity in an arbitrary direction gives $C(v,D(v,v))+D(v,C(v,v))=0$. Both vector terms must therefore vanish. Differentiating the first term gives $C_{D(v,v)}=-2C_vD_v$. The left side is self-adjoint, and hence $C_vD_v=D_vC_v$.

## Rank-one fields

If a smooth field of rank at most one is nonconstant on a connected open domain, it has a point of derivative rank one. On a neighborhood of this point the constant-rank theorem gives $C(x)=\gamma(f(x))$, where $f$ is a scalar submersion and $\gamma'(t)\ne0$. For each nearby $t$, apply the preceding characteristic calculation at any point of the level $f=t$ with normalized covector $df$. For a fixed $v$, put $A(t)=\gamma(t)_v$ and $B(t)=A'(t)$. The calculation gives $AB=BA$ and $ABv=0$ throughout this scalar interval.

On the dense open set of times where the matrix $A(t)$ has locally constant rank, rank tangency implies $B(\ker A)\subseteq\operatorname{im}A$. Commutation also implies $B(\ker A)\subseteq\ker A$. Since $A$ is self-adjoint, $B$ annihilates $\ker A$. As $B$ is self-adjoint too, $\operatorname{im}B$ is orthogonal to $\ker A$. But $ABv=0$, so $Bv$ lies in both spaces and is zero. Local constancy of rank on a dense open set follows by choosing a point of maximum rank in each interval and using a nonvanishing minor. Continuity now gives $B(t)v=0$ for all $t$. This holds for arbitrary $v$, and polarization gives $\gamma'=0$, a contradiction.

The argument excludes rank-one solutions and gives a necessary pointwise characteristic condition; neither statement proves that every unrestricted smooth solution of the quartic system is constant.

For an independent arithmetic cross-check of the coefficient expansions, run `python verify_characteristic_rows.py`. This evaluates the original vector equation at five spatial-parameter samples, exactly interpolates in the parameter, and tests the displayed rows for all 400 pairs of elementary cubics in dimension four at the stated transverse vector. The all-dimensional assertion uses the algebraic argument above.
