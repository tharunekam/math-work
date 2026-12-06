# Infinitesimal orthogonal automorphisms in the joint normal kernel

Let $E$ be a finite-dimensional real Euclidean space. Write $C,D$ for symmetric cubic tensors, with $C_x v=C(x,v)$, $F(x)=C(x,x)$ and $G(x)=D(x,x)$. Suppose $M$ is skew-adjoint and an infinitesimal automorphism of the product:

    M C(u,v) = C(Mu,v) + C(u,Mv).                                    (1)

Suppose some $D$ satisfies the active-output normal equation for every $x$:

    C_x G − 2 D_x F + 2 C_x² Mx + 5 C_x MF − 2 C_(Mx) F = 0.         (2)

**Theorem.** The image of $M$ lies in the radical of $C$, and $M$ vanishes on the span of all products $C(u,v)$. In particular, for full support the only pair is $M=D=0$. Every projective singular locus and every Euclidean dimension are allowed. The scalar normal equation already follows from (1) and skew-adjointness.

This excludes the entire infinitesimal orthogonal automorphism subspace of a full-support cubic. It also proves that whenever a joint solution splits as an infinitesimal orthogonal automorphism plus an operator anticommuting with every $C_x$, the automorphism component is zero. Subtract the explicit joint solution for the anticommuting component and apply the theorem.

## The rotation and its largest frequency

The compact closure of $exp(tM)$ preserves $C$ by (1) and commutes with $M$. Average $D$ over this group. Equation (2) is affine-linear in $D$ and equivariant, so the averaged tensor is another partner and satisfies (1) with $D$ in place of $C$. On full support, uniqueness of the partner also gives this invariance directly. Pair (2) with $Mv$ at position $v$. The identities $C_v Mv=MF(v)/2$ and $D_v Mv=MG(v)/2$ give

    (3/2) 〈G(v),M F(v)〉 + 3 ‖M F(v)‖² − 2 〈F(v),F(Mv)〉 = 0.        (3)

Decompose the real space orthogonally into its fixed space and positive-frequency spaces $V_a$. On $V_a$, $M=aJ_a$ with $J_a$ an orthogonal complex structure. In the complexification, (1) adds the input frequencies: the product of eigenvectors with frequencies $s,t$ belongs to frequency $s+t$ or is zero. The same holds for the averaged $D$.

Assume $M$ has largest positive frequency $ω$. For any $y$ in $V_ω$, the absence of frequency $2ω$ gives $MF(y)=0$. Hence $F(exp(tM)y)=F(y)$. Its first and second derivatives give $C(y,My)=0$ and $F(My)=ω²F(y)$. Equation (3) at $y$ then gives $-2ω²‖F(y)‖²=0$. Thus $C(V_ω,V_ω)=0$ by polarization. For fixed $z$, $C(y,z)$ belongs to $V_ω$ and has zero pairing with that entire space by cubic symmetry. Thus $C(V_ω,ker M)=0$.

## Two identities on one remaining frequency pair

Fix $y$ in $V_ω$. For $0<a<ω$ put $b=ω-a$. The product $C(y,x)$ of $y$ with $x$ in $V_a$ is already zero if there is no space $V_b$. Otherwise write $K=C_y:V_a→V_b$ and $P=D_y:V_a→V_b$. The reverse blocks of the full self-adjoint operators $C_y,D_y$ are $K^*,P^*$. The frequency rule gives

    K J_a = −J_b K,    P J_a = −J_b P,    C_(J_ω y) x = J_b Kx.

These relations are valid when $a=b$ as well. For example, only the pairs of complex frequencies $+ω,-a$ and $-ω,+a$ survive; applying the complex structure to the lower input contributes the opposite sign to its action on the output.

Differentiate (2) at $y$ in a direction $x$. Use $F(y)=0$, $C_y My=0$, the self-adjointness of each cubic multiplication, and $C_(My)=M C_y-C_y M$ from (1). Before taking blocks, the resulting linear operator identity is

    C_(G(y)) + 2 C_y D_y − 4 D_y C_y + 16 C_y M C_y − 4 M C_y² = 0.  (4)

In detail, the derivative of $2 C_v² Mv$ contributes $2 C_y² Mx+2 C_y C_(My)x=2 C_y M C_y x$. The derivative of $5 C_v M F(v)$ contributes $10 C_y M C_y x$. The derivative of $-2 C_(Mv) F(v)$ contributes $-4 C_(My) C_y x$.

Compress (4) to $V_a$ and take half its difference from its adjoint. The first term disappears. In the next two terms the result is $3(K^*P-P^*K)$. Also $K^* M K=-bJ_a K^*K$ and $K^*K$ commutes with $J_a$. Therefore

    3(K*P − P*K) = (16b+4a) J_a K*K.

Here and below the star denotes the real adjoint. Pair the identity at $x$ with $J_a x$. The left side is $-6〈Px,J_b Kx〉$, using both anticommutation relations. We get

    −6 〈Px,J_b Kx〉 = (16b+4a) ‖Kx‖².                              (5)

Independently take the coefficient of $s²$ in (3) at $v=x+s y$. The mixed part of $F(v)$ is $2s Kx$. The mixed part of $F(Mv)$ is $2s aω Kx$, since $C(J_a x,J_ω y)=Kx$. The two unmixed top-square terms of $F(v)$ and $F(Mv)$ vanish. The top-square term $D(y,y)$ is fixed and contributes zero when paired with $MF(x)$. Thus the coefficient, divided by four, is

    (3/2)b 〈Px,J_b Kx〉 + (3b²−2aω) ‖Kx‖² = 0.                     (6)

Substitute (5) into (6). The coefficient of $‖Kx‖²$ is $-b²-ab-2aω=-ω(b+2a)$. It is strictly negative, so $Kx=0$ for every $x$. This eliminates every remaining product with a top-frequency input. In particular $V_ω$ lies in the radical of $C$.

## Completion and provenance

On full support the top-frequency conclusion contradicts nonzero $M$. Therefore $M=0$, and the [full-support zero-normal elimination theorem](SymmetricCubicElimination.md) gives $D=0$. In general the radical $N$ and $N^⊥$, the span of products, are preserved by the orthogonal automorphisms of $C$. Restrict (2) to $N^⊥$ and project its output to that space. Since $C$ vanishes on radical inputs, the restriction of $D$ to its three active slots provides a partner for the full-support restriction of $C$. Hence $M$ vanishes on $N^⊥$ and, by skew-adjointness, its image lies in $N$.

The scalar and active normal equations derive from JD Jones's midpoint quartic. The preceding Gaussian trace and frequency calculations supplied initial special cases. The final proof uses rotation invariance, the linear term of the vector equation at a maximal-frequency input, and a second independent coefficient of its contraction. The [coefficient verification](verify-automorphism-frequency-elimination.mjs) checks the differentiated operator, its skew block and both pointwise pairings on explicit integral tensor families. The dimension-independent proof has not yet been formalized in Lean.

- [Normal equation derivation](../midpoint-packaging/compact-f7/coupled-normal-quartic/RankFourCoupledNormalQuartic.md)
- [Gaussian identities and the rank-four calculation](AutomorphismGaussianRigidity.md)
- [Anticommuting partners](AnticommutingNormal.md)
- [Orthogonal factorization and the radical](OrthogonalJointKernel.md)
