# Local closure of the 5 by 5 projective grid

For the labeled dual grid with triples $(A_i,B_j,C_{i+j})$, $0\le i,j\le4$, write $f_{ij}$ for their collinearity determinant in local affine charts. At the configuration dual to the lines $x=i,$ $y=j,$ $x+y=k$, deleting any one of 19 specified equations leaves the same local zero set as all 25 equations. In particular, the omitted-determinant premise in `tripartite-grid-next.md` holds for any cell in the support of the unique stress. This is a local assertion about labeled projective incidences.

## Exact ranks

The companion `check-grid-cubic-jacobian.py` evaluates the determinants and their 25 by 38 matrix of partial derivatives at five exact rational configurations. Each has 19 distinct finite points, 25 vanishing determinants and Jacobian rank 24. The single-deletion ranks, common to all five examples, are

| $i\backslash j$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| 0 | 23 | 23 | 24 | 24 | 24 |
| 1 | 23 | 24 | 24 | 24 | 24 |
| 2 | 24 | 24 | 24 | 24 | 24 |
| 3 | 24 | 24 | 24 | 24 | 23 |
| 4 | 24 | 24 | 24 | 23 | 23 |

One example is the specified concurrent-carrier configuration itself. Two lie on the split nodal cubic $xy=x^3-1$, parametrized by $P(t)=(t,t^2-1/t)$. A product-one triple of distinct parameters is collinear, by restricting a line to the parametrization. The three lists of parameters are $a r^i,b r^j,(ab r^k)^{-1}$ for $(a,b,r)=(3,5,2)$ and $(5,7,3)$. Two smooth examples lie on $y^2=(x-e_1)(x-e_2)(x-e_3)$. Use $T_l=(e_l,0)$ and points $A_i=T_1+[i-2]G,$ $B_j=T_2+[j-2]G,$ $C_k=T_3+[4-k]G$. The examples use roots $(-5,0,5)$ and $G=(-4,6)$, or roots $(-4,-1,5)$ and $G=(-3,4)$. The script computes coordinates by rational elliptic addition and verifies the determinants independently. In each matrix the transpose has a one-dimensional kernel. Deleting a row preserves rank exactly when its coefficient in a kernel generator is nonzero.

There is a geometric reason for the six zeros. The vertices $C_0,C_8$ each occur once and force those coefficients to vanish. Each of $C_1,C_7$ occurs on two distinct incidence lines, whose independent normals force both corresponding coefficients to vanish. The four nonconcurrent samples alone would give no implication at the concurrent base. The following argument works at that base itself.

## A 14-dimensional family through the concurrent base

Write $L_A,L_B,L_C$ for the three carrier lines in the dual projective plane. Their common point is distinct from all 19 marks. Start with the reducible cubic $F_0=L_A L_B L_C$. Vary the homogeneous cubic $F$ freely in a normalized projective coefficient chart about $F_0$ (nine parameters). Choose three points $A_0,A_1,B_0$ on $F$ near the marked base seeds (three further parameters). Each base seed is smooth on $F_0$, so the implicit function theorem parametrizes it by a coordinate along its carrier and the nine cubic parameters.

Write $P*Q$ for the residual intersection of their chord with $F$. At the base, each chord used below joins marks on distinct carriers and meets the third carrier at its marked third point. It has three distinct simple intersections because it misses the common point of the three carriers. The entire finite sequence of residual intersections therefore depends smoothly on the parameters near the base. The neighborhoods may be chosen so all marks remain distinct. Construct the remaining marks as follows.

1. Set $C_0=A_0*B_0,$ $C_1=A_1*B_0,$ and $B_1=A_0*C_1$.
2. For $l=2,3,4$, successively set $C_l=A_{l-1}*B_1,$ $A_l=B_0*C_l,$ and $B_l=A_0*C_l$.
3. For $k=5,6,7,8$, set $C_k=A_4*B_{k-4}$.

These operations recover the labeled grid at $F_0$. For smooth $F$, choose a flex on its complexification as group origin. A third intersection equals the negative of the sum of the first two. Writing $R=A_1-A_0$, the recursion gives $A_i=A_0+iR,$ $B_j=B_0+jR,$ $C_k=-A_0-B_0-kR$. Thus all 25 named triples are collinear. The construction produces real points from real parameters regardless of the flex used to verify the identities. Smooth cubics are dense in the coefficient chart, since the singular cubics lie in the zero set of a nonzero discriminant polynomial. The seed coordinates and coefficients vary independently. Continuity extends all these identities to the entire parameter neighborhood. [MIT 18.783, elliptic-curve group law](https://math.mit.edu/classes/18.783/2023/LectureNotes2.pdf).

Each of $C_0,C_8$ belongs to just one named triple. Slide the constructed $C_0$ along $A_0B_0$ and $C_8$ along $A_4B_4$ independently, by a local smooth line parameter with nonzero endpoint derivative and parameter zero at the constructed point. These two extra parameters preserve all named incidences. The 17 other marks still lie on $F$. Denote the resulting map from a 14-dimensional parameter neighborhood to the 38-dimensional space of labeled configurations by $\Phi$.

Suppose a tangent vector at the base fixes all 19 output points to first order. Differentiating $F(P)=0$ at each of the 17 unslid marks shows that $\dot F$ vanishes at these base points. They comprise five distinct points on $L_A$, five on $L_B$, and seven on $L_C$. A binary homogeneous cubic vanishing at four distinct projective points vanishes identically. Each carrier form therefore divides $\dot F$, so $\dot F$ is proportional to $F_0$. The coefficient normalization makes its projective derivative zero. The three seed marks are fixed to first order, so all three seed-coordinate velocities vanish. Every unslid construction is then stationary, including the original endpoint locations. The two sliding parameters must also have zero velocity because each would move its own endpoint with nonzero derivative. This proves that $D\Phi$ has rank 14 at the base.

## Local consequence and scope

Choose any cell $e$ marked 24 in the deletion table. The 24 retained equations define a smooth local manifold $M$ of dimension $38-24=14$ through the base, by the implicit function theorem. The map $\Phi$ takes values in $M$ and its derivative there is an isomorphism. By the inverse function theorem its image contains a relative neighborhood of the base in $M$. Throughout this neighborhood $f_e=0$. In particular the full incidence zero set is also smooth of dimension 14 there. Projective recharting and a fixed projective transformation preserve the conclusion, since they act as local diffeomorphisms on the marked points and change incidence determinants by nowhere-zero factors.

For the residual calculation, use submersion coordinates $(z,u)$ with $u=(f_s)_{s\ne e}$. Since $f_e(z,0)=0$, integration of its derivative along the segment from $(z,0)$ to $(z,u)$ gives $f_e=\sum_{s\ne e}a_s f_s$ with smooth local coefficients. At the base $df_e=\sum a_s df_s$. Hence any convergent rescaling of the full residual vector along a configuration sequence approaching the base lies in the image of the base Jacobian. This addresses the tangential-motion issue even if the coordinate velocities divided by the residual scale are unbounded.

On this local component the full rank is exactly 24 throughout a sufficiently small neighborhood: the retained minor remains nonzero, and the 14-dimensional tangent space lies in the full Jacobian kernel. Smooth on-cubic grids occur arbitrarily close to the concurrent base. The unrestricted Erdős circle count would still require an extraction argument or uniform obstruction that connects arbitrary dense configurations to this particular labeled projective neighborhood.
