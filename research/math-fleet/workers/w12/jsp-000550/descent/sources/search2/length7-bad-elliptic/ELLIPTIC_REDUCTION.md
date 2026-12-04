# Explicit reductions of the length-seven grid to a fixed elliptic curve

Let $F(X)=X(X^2-1)(X^2-4)(X^2-9)$ and let $J_r$ be the genus-six quotient Jacobian for $F(y)=rF(x)$ with $r=b/a$. For 17 places of 11 admissible coefficients, the group $J_r(\mathbb Q_p)$ has explicit simultaneous homomorphisms to $\mathbb Z/3$ and to the degree-zero Picard group of a single plane cubic over $\mathbb F_p$. Evaluating the sixteen generic grid generators uses at most a 64-point elliptic group. For $r=60$ the two places $p=59,61$ impose three independent binary conditions on a 2-divisible grid combination. This is a number-field specialization test using singular reductions of the genus-six curve. It does not classify points on any one of the number-field fibers.

## A regular model and its two components

Suppose $p>7$, $p\ne197$, and $v_p(b-\epsilon a)=1$ for $\epsilon=\pm1$, with $a,b$ coprime. Set $Y=\epsilon y$, so the reduction satisfies $F(Y)=F(x)$. The plane curve has two components, the diagonal and the residual sextic defined by $(F(Y)-F(x))/(Y-x)=0$. The six critical values are distinct and nonzero modulo $p$: the resulting critical polynomial, its leading and constant coefficients and its discriminant are checked in the code to have no bad prime outside $2,3,5,7,197$. The intersections occur at the six simple critical points, with distinct tangent lines. These are all singularities because distinct critical points have distinct values. The sextic is geometrically irreducible: a three-part partition of degree seven would give at least eleven transverse intersections. It is itself smooth since each of the six nodes is already an intersection of the two distinct components.

The total plane model over $\mathbb Z_p$ is regular. At a node one may work over an unramified extension and lift its critical abscissa by Hensel. The special fiber has an ordinary crossing; the smoothing term is $(1-\epsilon r)F(x)$ with valuation one, since the critical value is a unit. Thus the total local equation is regular of thickness one. Elsewhere smoothness of the fiber suffices. The sign involution pairs the six nodes freely. Its fixed points, the origin and the seven geometric poles, are in the smooth locus; there the tame nontrivial involution negates a relative local parameter. An anti-invariant parameter is obtained by antisymmetrization, so the quotient local rings are regular. Consequently the quotient model has two reduced components, the rational diagonal $L$ and a smooth residual curve $R$, meeting in three geometric transverse nodes $N=L|_R$. Both components are defined over $\mathbb F_p$. In particular a rational integral section cannot pass through a node, since the two vanishing parameters there have product of valuation one.

## Removing all vertical ambiguity

Write $E$ for the plane cubic in homogeneous coordinates $[u:v:h]$ given by
$$
 u^3-5vu^2+6v^2u-v^3-14(u^2-3vu+v^2)h+49(u-v)h^2-36h^3=0 .
$$
The map $e:R\to E$ comes from $u=(x+Y)^2,\ v=xY,\ h=1$. Indeed the complete homogeneous symmetric polynomials of degrees six, four and two in $x,Y$ give exactly the displayed equation. The rational map extends on the smooth projective normalization, and gives the quotient by interchanging $x$ and $Y$ on a dense open. The certificate checks geometric smoothness of $E$ in all three projective charts for every used characteristic. The three nodes have $u=4v$, with $v=x^2$ satisfying $7v^3-70v^2+147v-36=0$. These are distinct and account for the full line section $e_*N$, so its class is $\mathcal O_E(1)$.

A rational degree-zero line bundle on the generic curve extends to the regular model by taking the closure of a divisor; the section at the origin identifies rational classes with such line bundles. Choose an extension $\mathcal A$ and write $d=\deg(\mathcal A|_R)$. The following two quantities depend only on its generic class:
$$
 \delta_p(\mathcal A)=d\bmod3,\qquad
 \Psi_p(\mathcal A)=e_*\left((\mathcal A|_R)^{\otimes 3}(-dN)\right)\ \in\operatorname{Pic}^0(E)(\mathbb F_p).
$$
Here $e_*$ is divisor pushforward or the norm on line bundles, in additive notation when appropriate. In fact any two extensions differ by a vertical divisor. The whole special fiber restricts trivially, and adding $L$ to the extension adds $N$ to its restriction on $R$ and three to $d$. Both expressions are unchanged. This construction proves the stated homomorphisms directly without choosing a generator of any torus or an origin of $E$. The mod-three map agrees with the component group description from the graph consisting of two vertices joined by three edges.

Write $O$ for the quotient image of the origin. It reduces to $L$ away from the nodes since $F'(0)$ is a unit. For any rational point $P$ reducing on $L$ the two images of $[P-O]$ vanish. For $P$ reducing on $R$ they are
$$
 \delta_p([P-O])=1,\qquad
 \Psi_p([P-O])=[3e(P)-\mathcal O_E(1)] .
$$
In particular a grid point $(i,j)$ reduces on $L$ exactly when $\epsilon j=i\bmod p$. These formulas apply equally to the reduction of a prospective affine integer solution.

## Measured independent characters

The script uses the sixteen grid sections from the generic integral basis. It enumerates every projective point on $E$, performs tangent/chord addition including tangencies and rational flexes, finds every $\ell E$ and exhausts all its cosets. For any chosen origin $B\in E(\mathbb F_p)$ the third point of the tangent at $B$ represents $\mathcal O_E(1)-3B$. The script subtracts that exact correction; it does not treat an arbitrary $B$ as a flex. For a fixed $\ell$ the code stacks the binary or odd-primary rows across relevant primes and computes rank over $\mathbb F_\ell$. The mod-three component row is included independently.

| $r$ | bad primes and elliptic orders | measured joint ranks $\ell:\dim$ |
|---|---|---|
| $6/5$ | $11:17$ | $3:1,\ 17:1$ |
| $12/5$ | $17:25$ | $3:1,\ 5:1$ |
| $10/3$ | $13:19$ | $3:1,\ 19:1$ |
| $15/4$ | $11:17,\ 19:23$ | $3:2,\ 17:1,\ 23:1$ |
| $20/3$ | $17:25,\ 23:31$ | $3:2,\ 5:1,\ 31:1$ |
| $15/2$ | $13:19,\ 17:25$ | $3:2,\ 5:1,\ 19:1$ |
| $10$ | $11:17$ | $3:1,\ 17:1$ |
| $12$ | $11:17,\ 13:19$ | $3:2,\ 17:1,\ 19:1$ |
| $20$ | $19:23$ | $3:1,\ 23:1$ |
| $30$ | $29:37,\ 31:40$ | $2:2,\ 3:2,\ 5:1,\ 37:1$ |
| $60$ | $59:64,\ 61:60$ | $2:3,\ 3:2,\ 5:1$ |

A viable next use of these rows is to combine them with independent good-place characters at the **same** coefficient and prime $\ell$. At $r=60$, for example, the exact three binary rows reduce the target from nine to six further independent rows to reach grid rank nine, because the previously computed good reduction at 13 has odd order 20,803,743, excluding rational 2-torsion. These maps also supply necessary local conditions for proposed global elliptic logarithm coefficients at these primes. The measured ranks by themselves give no upper bound for the rational Jacobian and do not exclude an unrestricted collision.

Run \(\texttt{python3 component.py}\) and compare with component.json. The requirements are Python 3 and SymPy. The output contains every elliptic image and finite character column.
