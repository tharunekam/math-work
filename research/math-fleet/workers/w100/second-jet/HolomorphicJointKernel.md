# The joint kernel for real parts of holomorphic cubics

Let $h$ be a complex homogeneous cubic on a finite-dimensional Hermitian space. Write $f=\operatorname{Re}h$, and let $C$ be its symmetric real product, normalized so that $F(x)=C(x,x)=\nabla f(x)$. Assume full support, meaning that the real span of the values of $C$ is the whole space. The trilinear centroid consists of the complex-linear maps that may be moved between any two slots of the complex polarization of $h$ without changing the answer. For a complex-linear map $Z$, this is equivalent to $C_xZ=Z^*C_x$ for every $x$, where $C_xy=C(x,y)$ and the adjoint is Hermitian.

**Theorem.** Every complex-linear operator $L$ having a symmetric cubic partner $D$ in the two midpoint normal equations is a skew-Hermitian member of the trilinear centroid. Conversely, every such centroid member has the unique partner $D=-LC/3$. The cubic can have arbitrary singularities and arbitrary Hessian rank.

If the complex Hessian determinant of $h$ is not identically zero, this classifies **all real-linear operators** in the joint kernel. No scalar-centroid hypothesis is needed. The anti-linear part then vanishes by the independent-variable argument in [HolomorphicNormalKernel.md](HolomorphicNormalKernel.md).

## The partner descends through the gradient

Write $G(x)=D(x,x)$. The active normal equation is
$$
 C_xG-2D_xF+2C_x^2Lx+5C_xLF-2C_{Lx}F=0.
$$
The scalar equation and the Hermitian form on the symmetric square give a complex-linear operator $\beta$ with
$$
 C_xLx=\beta F,\qquad \operatorname{sym}\beta=\tfrac54\operatorname{sym}L,
 \qquad Z=L+2\beta^*\ \text{in the centroid}.
$$
Here $\operatorname{sym}A=(A+A^*)/2$. These statements use full support and follow from the scalar calculation in [HolomorphicNormalKernel.md](HolomorphicNormalKernel.md).

Multiplication by a primitive cube root of unity fixes $f$ and commutes with $L$. Average the partner over this order-three group. The real cubic underlying the resulting $D_0$ has only its pure holomorphic and antiholomorphic terms. A mixed tridegree has phase weight $1$ or $-1$ and averages to zero. Thus in complex orthonormal coordinates there are complex symmetric bilinear maps $T,U$ such that
$$
 C(z,v)=\overline{T(z,v)},\qquad D_0(z,v)=\overline{U(z,v)}.
$$
The complex trilinear forms determined by these bilinear maps are symmetric in all three slots.

Set $H(z)=T(z,z)$ and write $\bar T_w(v)=\bar T(w,v)$ for the map with conjugated coefficients. The active equation has bidegree $(2,1)$. Replacing $\bar z$ by an independent variable $w$ gives
$$
 \bar T_w U(z,z)-2\bar U_w H(z)
 +\bar T_w(2\bar\beta+5\bar L)H(z)
 -2\bar T_{\bar L w}H(z)=0.
$$
The identity uses $T(z,Lz)=\bar\beta H(z)$. Independence of $w,z$ follows by polynomial identity in the real and imaginary coordinates. Polarization in $z$ therefore gives $\bar T_w U(v)=0$ for every $v\in\ker(T:\operatorname{Sym}^2V\to V)$ and every $w$. The common radical of $\bar T$ is zero by full trilinear symmetry and full support. Thus $\ker T\subseteq\ker U$. The map $T$ is surjective, so $U$ factors uniquely through $T$. Returning to the real product, this says $D_0=PC$ for a complex-linear $P$. Symmetry of $D_0$ now puts $P^*$ in the centroid.

## The two slot identities

Substitute $D_0=PC$ and use the same separation of $w,z$. Since the values of $H$ span the target, one obtains an operator identity for every $x$,
$$
 C_x(P+2\beta+5L)=2P C_x+2C_{Lx}.
$$
Polarizing the scalar identity gives $C_{Lx}+C_xL=2\beta C_x$. Hence, for $Q=P+2\beta$ and $X=Q+7L$,
$$
 C_xX=2Q C_x .
$$
In particular $C(x,Xy)=C(Xx,y)$ by symmetry in $x,y$. Trilinear symmetry moves $X$ into every slot, so $X$ belongs to the centroid. The same identity reads $X^*C_x=2QC_x$, and full support gives $X^*=2Q$. Taking adjoints in $Q=P+2\beta$ consequently gives
$$
 L=P^*+Z-X/2.
$$
All three terms on the right belong to the centroid. It follows that $L$ belongs to it as well, and $C_xLx=L^*F(x)$ forces $\beta=L^*$. Comparing symmetric parts with the scalar identity yields $\operatorname{sym}L=0$.

For this skew $L$, $C_xL=-LC_x$. The identity $X^*=2Q$ reduces to $P^*=2P+L$. Its adjoint then gives $P=-L/3$. This determines the averaged partner. Any difference between an original partner and this partner solves the homogeneous equation $C_xG-2D_xF=0$ and vanishes by full support and [symmetric cubic elimination](SymmetricCubicElimination.md). The [anticommuting construction](AnticommutingNormal.md) verifies the converse for every skew centroid member. The original midpoint equations and their hypotheses come from [JD Jones's quartic](../midpoint-packaging/compact-f7/coupled-normal-quartic/RankFourCoupledNormalQuartic.md).

## A non-skew solution of the scalar equation

Take $h(x,y)=x^2y-i x^3$ in the standard Hermitian metric, $N(x,y)=(0,x)$ and $A=\operatorname{diag}(i,-2i)$. The centroid contains $N$ and the infinitesimal stabilizer contains $A-3N$, as direct differentiation of $h$ shows. The scalar parametrization from the earlier paper applied to $Z=21N$ and $S=A-3N$ gives the non-skew scalar solution $L=A+18N$ after an overall rescaling. The Hessian determinant is $-4x^2$. Symmetry of the two Hessian coefficient matrices after right multiplication by a centroid element forces that element to have the form $\lambda I+\nu N$. Its skew members are exactly the imaginary scalar multiples of $I$. Thus the full real joint kernel is the phase line, and the displayed non-skew scalar solution has no partner.

A separate [integer verification](verify_holomorphic_joint.cjs) evaluates the scalar polynomial on the full five-by-five-by-five-by-five grid and the active polynomial on the four-by-four-by-four-by-four grid. It verifies the phase partner and the non-skew scalar equation directly. Modulo 1,009 the scalar matrix has rank 14 on 16 operator columns, while the joint matrix has rank 35 on 36 columns. The partner matrix has rank 20 and gains a rank when the non-skew forcing vector is adjoined. These computations independently certify the example. [Exact counts](holomorphic-joint-check.json)

The general argument is a paper proof. The homogeneous symmetric-cubic elimination theorem used for uniqueness has a [Lean kernel receipt](verified-47599750946/kernel-receipt.json).
