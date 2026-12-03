# The sixth-order obstruction for dual geodesic midpoints

Let $C$ be the value of a smooth symmetric cubic field, written as its Euclidean vector-valued product. Denote its spatial derivatives of orders one, two, three by $B,H,J$. Each derivative has symmetric derivative slots and three symmetric cubic slots after lowering the output. At a fixed base point put $q=C(h,h)$, $b=B_h(h,h)$, and $U=H_{hh}(h,h)$. The endpoint pair is $x\pm\tau h/2$.

## Derivation and normalization

For either connection, solve the boundary equation in the centered parameter $-1/2\le s\le1/2$, with endpoint displacement $\pm\tau h/2$. For the positive connection write the displacement as $\sum_{j\ge1}\tau^j y_j(s)$ to finite order six, where $y_1=sh$ and $y_j(\pm1/2)=0$ for $j\ge2$. Collecting powers in the geodesic ODE gives

$$
y_n''=-\sum_{r=0}^{n-2}\frac1{r!}
\sum_{j_1+\cdots+j_{r+2}=n}
(D^r C)_{y_{j_1},\ldots,y_{j_r}}
(y'_{j_{r+1}},y'_{j_{r+2}}).
$$

All summation indices $j_i$ are positive. The inverse of the second derivative with these zero boundary values sends $s^m$ to
$$
\frac{s^{m+2}-2^{-(m+2-p)}s^p}{(m+2)(m+1)},\qquad p=m\bmod 2 .
$$
Each tensor node changes sign for the negative connection. Only trees with an even number of nodes contribute to the sum of the two midpoints, with multiplier two. The fourth-order coefficient is precisely $E(C,B)/192$, with
$$
E(C,B)=2C(h,b)+5B_q(h,h)-4B_h(h,q).
$$
This matches Theorem 9.2 of Nielsen and Okamura. The sixth-order coefficient multiplied by $23040$ is $F_6$. Its twenty $C^3B$ terms are denoted $T_C B$ and recorded individually in `sixth-order-coefficients.json`. Its seven other terms give the following compact identity after subtracting twice the second spatial derivative of $E$ in direction $h$:
$$
F_6-2D^2_{hh}E
 = T_C B-J_{qhh}(h,h)+4B_U(h,h)-8B_h(U,h)
           -14H_{bh}(h,h)+10H_{hh}(b,h).
$$
In particular, a midpoint-invariant field satisfies the displayed identity with its left side zero.

The finite Taylor expansion is valid for the local geodesic branch by smooth dependence of the ODE on initial data and the inverse function theorem for $(p,v)\mapsto(p,\exp_p(v))$. At $(x,0)$ its derivative in velocity is the identity, by linearizing the zero-velocity solution. After restricting the endpoints to a neighborhood of $(x,x)$, both branches stay in the given open set and have initial velocities under the bound in the registered hypothesis. This gives the analytical bridge at the level of ordinary finite-dimensional analysis. No Lean smooth-dependence bridge or official checker receipt is asserted here.

## Elimination of all higher jets

Write $S(C)B=E(C,B)$ as a map into vector-valued homogeneous quartics in $h$. On second and third derivative tensors define $P_C H=(S(C)H_x)_x$ and $P_C^{(2)}J=(S(C)J_{xy})_{xy}$. Differentiating in the base yields the necessary equations
$$
\begin{aligned}
P_C H&=(-S(B_x)B)_x,\\
P_C^{(2)}J &=
  \big(-S(H_{xy})B-S(B_x)H_y-S(B_y)H_x\big)_{xy}.
\end{aligned}
$$
At fixed $C,B$ these are linear in the unknowns $H,J$, as is $F_6=0$. This gives a first-jet-only obstruction in every dimension. Form the matrix $L(C,B)$ of these three linear equations with their unknown terms on the left. Its right-hand side is $v(C,B)=((-S(B_x)B)_x,0,-T_C B)$. A necessary condition is
$$
\operatorname{rank} L(C,B)=\operatorname{rank}[L(C,B)\mid v(C,B)] .
$$
This rank comparison also works at singular $C$, since no inverse is assumed. It is an effective elimination criterion. No proof that this criterion forces the Codazzi condition on every stratum is presently available.

If $P_C$ is injective, $P_C^{(2)}$ is injective by fixing one derivative slot. Left inverses successively recover $H$ as a quadratic and $J$ as a cubic expression in $B$, for compatible jets. The remaining sixth-order condition has the exact form $T_C B + R_C(B,B,B)=0$. If $T_C$ is injective on $\ker S(C)$, every compatible nonzero first derivative obeys a positive lower bound $\|B\|^2\ge\sigma/\|R_C\|$, where $\sigma>0$ is the least singular value on that kernel and the last norm bounds the cubic on the unit sphere. If the cubic vanishes identically, the derivative must vanish. This is a necessary estimate for actual fields at that fixed cubic value; it supplies no contradiction for a general large derivative.

## Tensor eigenvectors and non-Codazzi infinitesimal directions

Suppose $C(h,h)=\lambda h$, $R=B_h(h,h)$, and $S(C)B=0$. Then $C(h,R)=-\lambda R/2$. Evaluating the twenty rooted tensors using just those two relations gives
$$
(T_C B)(h)=\lambda^3 R .
$$
There is an independent ODE check. Take unit $h$, normalize the background to $C(h,h)=h$, and perturb the constant field by $\varepsilon B_x$. For endpoints $\pm a h$, the positive geodesic is $u h+\varepsilon v(u)R+O(\varepsilon^2)$. Its scalar base equation is $u''+(u')^2=0$, where the derivatives are in the geodesic parameter, and its midpoint coordinate is $m=\log\cosh a$. In the coordinate $u$, the first variation solves
$$
v_{uu}-2v_u=-u,\qquad v(-a)=v(a)=0.
$$
The negative connection yields $v_- (u)=v_+(-u)$. The coefficient of $\varepsilon$ in the dual midpoint sum is therefore
$$
  2v(m)R=\tfrac12\big[(\log\cosh a)^2+\log\cosh a-a^2
                         +\tfrac a2\tanh a\big]R
         =\tfrac{a^6}{360}R+O(a^8).
$$
This verifies the $1/23040$ coefficient for spacing $\tau=2a$. For arbitrary nonzero $\lambda$ the change of variable $u\mapsto\lambda u$ contributes the factor $\lambda^3$.

At a constant cubic, linearization makes the terms quadratic in $B,H,J$ disappear. If $P_C$ is injective this forces the infinitesimal $H,J$ to vanish, and hence requires $T_C B=0$. Exact rational computations give the following ternary examples. The input entries are the raw entries of the symmetric cubic tensor. Thus $(a,b,c)$ denotes the polynomial $a x^3+3bxy^2+3cxz^2$.

| Cubic | Dimension of $\ker S(C)$ | Rank of $T_C\vert_{\ker S(C)}$ | Rank of $P_C$ out of 60 |
|---|---:|---:|---:|
| $(3,1,1)$ | 1 | 1 | 60 |
| $(0,1,-1)$ | 2 | 2 | 60 |
| $(0,1,1)$ | 1 | 1 | 60 |
| $6xyz$ | 2 | 2 | 60 |
| $x^3$ | 8 | 0 | 48 |
| $x^3+y^3$ | 1 | 0 | 59 |

The first four losses of infinitesimal directions occur already at linear order in the sixth-order equation. The independent first-prolongation work proves rigidity at those same representatives by an argument quadratic in $B$. These examples do not settle all cubic values.

## An all-orders limitation at cubics with a flat summand

Let $V=U\oplus W$ be orthogonal, $\dim W\ge2$, and fix a constant $C=C_U\oplus0$. For an arbitrary smooth cubic field $G$ on $W$ set
$$
K_\varepsilon(x)=C_U\oplus\varepsilon G(x_W).
$$
The two local geodesic boundary problems split over this orthogonal decomposition. On $U$ the midpoint identity holds for constant $C_U$. On $W$ the dual midpoint sum has the form $m_{\varepsilon G}(p,q)+m_{-\varepsilon G}(p,q)$, an even function of $\varepsilon$. Its first derivative vanishes for every endpoint pair. Thus every linearized endpoint and spatial differential condition, through every order, permits arbitrary $DG$ on that summand. For a concrete non-Codazzi variation in coordinates take $G(x)=x_1(dx_2)^3$. This rules out a universal *linearized* deduction of Codazzi at rank-deficient cubics. The nonlinear differentiated quartic may still force these first derivatives to vanish, and this construction gives no nonconstant example satisfying the exact midpoint identity.

The source conjecture for arbitrary smooth fields, including the implication from exact midpoint invariance to Codazzi, remains open in this work. Reproduction uses `python midpoint_jets.py` and `python sextic_first_jets.py`, with the adjacent first-prolongation routine available in `../affine/ternary-prolongation.py`.
