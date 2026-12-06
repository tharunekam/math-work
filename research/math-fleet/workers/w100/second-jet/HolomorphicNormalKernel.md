# Holomorphic cubics and the midpoint normal equations

Let $h$ be a homogeneous cubic on a finite-dimensional Hermitian space $V$, with complex trilinear polarization $c$. Use an orthonormal complex basis, let $H=∇h$ be the holomorphic coordinate gradient, and put $f=Re(h)$ on the underlying real Euclidean space. Its real gradient is $F(z)=overline{H(z)}$. Assume full support, equivalently that the values of $H$ span the complex target. Let $C$ be the real product with $C(z,z)=F(z)$ and $Jz=iz$. In this convention $C_xJ=-JC_x$.

**All complex-linear skew solutions.** The joint normal equations force every complex-linear skew operator $M$ to anticommute with every $C_x$. Its unique partner is $D=-MC/3$. This holds for arbitrary projective singularities and arbitrary Hessian rank.

**The full real problem under two hypotheses.** Suppose the complex polynomial $det(H')$ is nonzero, and the complex trilinear centroid of $h$ consists only of scalar multiples of the identity. Then every real-linear operator solving the two equations is $M=tJ$ for a real $t$, with $D=-MC/3$. The cubic may be projectively singular. The explicit ternary example below has a node.

The [full joint-kernel theorem](HolomorphicJointKernel.md) removes the skew assumption in the first statement and the scalar-centroid assumption in the second. It also gives an explicit non-skew scalar solution with no joint partner.

## Separating the real-linear modes

The scalar equation is $dP(z)[Mz]=5〈MF(z),F(z)〉$ for $P=‖H‖²$, with the real Euclidean pairing. Write $Mz=Lz+A\bar z$ for complex matrices $L,A$ in an orthonormal basis. Under the phase $z↦e^{iθ}z$, the complex-linear terms have frequency zero, the derivative in direction $A\bar z$ has frequencies $±2$, and the right-hand term from $A\overline{F(z)}$ has frequencies $±4$. Hence the complex-linear part satisfies the scalar equation separately, and the two other real terms vanish separately.

When $det(H')$ is nonzero, the frequency-two identity already gives $A=0$. Replace the conjugate variable by an independent complex vector $w$ and write $\bar H$ for the polynomial with conjugated coefficients. One obtains the complex bilinear identity

    (H'(z) A w)ᵀ bar(H)(w) = 0.

Full symmetry of the third derivative and arbitrariness of $z$ give $H'(\bar H(w))Aw=0$. The holomorphic map $\bar H$ has an invertible derivative at some point and its image contains a complex open set. Consequently $det(H'(\bar H(w)))$ is a nonzero polynomial. The displayed identity forces $Aw=0$ on a nonempty complex open set and hence everywhere. No skew-adjointness hypothesis on $M$ was used.

## The complex-linear scalar equation

Write $H(z)=T(z⊙z)$ for the complex-linear surjection $T:Sym²(V)→V$ in the chosen coordinates. For a complex-linear $L$, let $R$ be its infinitesimal action on symmetric squares, so $R(z⊙z)=Lz⊙z+z⊙Lz$. Write $sym(L)=(L+L^*)/2$ with the Hermitian adjoint. Equality of the coefficients of $z_i z_j \bar z_k \bar z_l$ in the scalar equation gives the Hermitian-form identity

    T* T R + R* T* T = 5 T* sym(bar(L)) T.                           (1)

Indeed the quartic evaluated on $z⊙z$ determines its whole Hermitian form on $Sym²(V)$ by independence of the holomorphic and antiholomorphic monomials. If $v$ belongs to $ker T$, (1) gives $T^* T Rv=0$ and hence $TRv=0$. There is therefore a unique endomorphism $B$ of the target with $TR=BT$. By surjectivity, $sym(B)=(5/2)sym(\bar L)$.

Returning to the real product, set $b=\bar B/2$. The derivative identity and its symmetric-part constraint are

    C_x Lx = b F(x),                   sym(b) = (5/4)sym(L).          (2)

Polarization and the adjoint of the first identity give

    C_(Lx) + C_x L = 2 b C_x,        C_(Lx) + L* C_x = 2 C_x b*.

Thus $Z=L+2b^*$ satisfies $C_x Z=Z^* C_x$. This says that $Z$ belongs to the trilinear centroid: application in one slot of $c$ has the same result as application in any other. Indeed (2) first gives the assertion for $Re(c)$, and complex linearity then gives it for $c$. Let $S=3L-Z$. Polarization of (2) gives that the sum of applying $L$ in each of the three slots equals applying $Z$ in a single slot. Therefore the sum of applying $S$ in all three slots is zero, so $S$ is an infinitesimal complex linear automorphism of $h$. Their symmetric parts satisfy $sym Z=-7sym S$.

Conversely, take any complex trilinear centroid element $Z$ and any infinitesimal complex linear automorphism $S$ satisfying $sym Z=-7sym S$. For $L=(Z+S)/3$ the same three-slot identity gives (2) with $b=(Z^*-L^*)/2$. Pairing with $F(x)$ recovers the scalar equation. This is an exact parametrization of all complex-linear scalar solutions. It is unique because a centroid endomorphism that is also an infinitesimal stabilizer has zero evaluation in every slot and then vanishes by full support.

If $L$ is skew, both $Z,S$ are skew by (2). The centroid identity now says $C_x Z=-Z C_x$. Subtract the explicit joint partner for $Z/3$. The remainder is a joint solution with orthogonal infinitesimal automorphism $S/3$. The [automorphism elimination theorem](AutomorphismKernel.md) gives $S=0$, so $L=Z/3$ anticommutes with the product and its partner is uniquely $-LC/3$.

If the centroid consists only of complex scalars, $Z=λI$. Now $sym S=-Re(λ)I/7$ is scalar, so $S=tI+K$ with $K$ skew. The flow $exp(sS)$ preserves the nonzero cubic, whereas its action on the supremum of $|h|$ over the unit sphere multiplies that supremum by $exp(3st)$. Thus $t=0$. In particular $Re(λ)=0$ and $L$ is skew. With the nonzero Hessian-determinant hypothesis the preceding mode separation leaves no other part of a real-linear $M$. The skew conclusion just proved gives $M=Z/3=t'J$. The [anticommuting construction](AnticommutingNormal.md) supplies and verifies the partner for every real $t'$.

## A singular example

Take $h(x,y,z)=x²z-xyz+y³$ on ordinary Hermitian three-space. The projective point $[0:0:1]$ is singular with nondegenerate quadratic part $x²-xy$ in the affine chart $z=1$. The Hessian determinant at $(1,1,1)$ is $-6$.

The coefficient matrices of the Hessian in $x,y,z$ are

    Aₓ = [[ 0, 0, 2], [ 0, 0,-1], [ 2,-1, 0]],
    Aᵧ = [[ 0, 0,-1], [ 0, 6, 0], [-1, 0, 0]],
    A_z = [[ 2,-1, 0], [-1, 0, 0], [ 0, 0, 0]].

A centroid matrix $Z$ makes all $A_i Z$ symmetric with respect to the complex bilinear transpose. The third matrix gives $Z₁₃=Z₂₃=0$ and $Z₂₂=Z₁₁+2Z₁₂$. The second gives $Z₁₂=0$, $Z₃₃=Z₁₁$ and $Z₃₂=-6Z₂₁$. The first then gives $Z₂₁=0$ and $Z₃₁=-2Z₃₂=0$. This proves the scalar-centroid hypothesis. The pointwise joint kernel on the six-dimensional real space is exactly the phase line.

The starting normal equations come from [JD Jones's midpoint quartic](../midpoint-packaging/compact-f7/coupled-normal-quartic/RankFourCoupledNormalQuartic.md). The Hermitian coefficient calculation, the separated antiholomorphic mode and the automorphism elimination are paper arguments. The general classification here awaits Lean formalization.
