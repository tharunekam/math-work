# Complex characteristics and finite type at every real cubic

Use the notation of the companion real-characteristics proof. Complexify all tensor spaces bilinearly. A covector is identified with a vector by the complex bilinear extension of the real inner product. The cubic value $K$ remains real.

**Theorem.** For nonzero complex $u$ and nonzero complex symmetric cubic $D$, the quartic symbol annihilates $u^\flat\otimes D$ if and only if $u\in U_\mathbb C$ and $D\in\mathrm{Sym}^3 U_\mathbb C^*$, where $U=\mathrm{rad}(K)$ and amplitudes on $U$ are extended by orthogonal projection. In particular there are no complex characteristics at any real full-support value, including values at which the full complexified map on unrestricted first jets has a kernel.

## A linear polynomial identity for the cubic amplitude

Write $s=u\cdot h$, $k=K(h,h)$, $k_u=u\cdot k$, $d=D(h,h)$, $g=h\cdot d$. The rank-one symbol equation is

    2s K(h,d) + 5kᵤ d − 2s (∂ₖd) = 0.

Here the derivative of $d$ is taken in velocity, in direction $k(h)$, giving $2D(h,k)$. Necessarily $s$ divides $k_u$. In fact, if it did not, factor $d=s^j d_0$ with $d_0$ not identically zero modulo $s$. After division by $s^j$, reduction modulo $s$ yields $(5-2j)k_ud_0=0$ in the domain $\mathbb C[h]/(s)$. The integer $j$ is one of $0,1,2$, a contradiction. Thus $k_u=s l$, with $l=m\cdot h$ for a unique complex vector $m$, possibly zero.

Cancel $s$, pair with $h$ and differentiate in $h$, as in the real proof. The resulting identities are

    2⟨k,d⟩ = 5l g,       6 K(h,d) = 5 m g + 10l d.             (1)

Conversely these two identities, together with $k_u=s l$, imply the original equation by differentiation of the first and substitution of the second. Thus the amplitude conditions (1) depend on $m$ alone. For any complex vector $v$ the second identity, using $\nabla g=3d$, implies

    (Tᵥh) · ∇g = 15(v·m) g,      Tᵥ = 6K(v,·) − 10 v ⊗ m.    (2)

Here $(v\otimes m)h=(m\cdot h)v$. Polarizing $k_u=s l$ gives

    2K(u,·) = u ⊗ m + m ⊗ u.

## Constraints from a nonreal plane

If the projective direction of $u$ is real, rescale it to be real. The real and imaginary parts of $D$ separately satisfy the real-characteristic equations. The real theorem gives the claimed support conditions. Assume from now on that $u$ does not have real projective direction. Multiplication of $u$ by a nonzero complex scalar and a real orthogonal change of frame give

    u=e+iτ f,       e,f real orthonormal,       0<τ≤1.

Indeed one may rotate the real and imaginary parts by a phase to make them orthogonal and order their lengths. The ratio of their lengths is $\tau$. This includes the complex isotropic case $\tau=1$.

Let $P=\mathrm{span}_{\mathbb R}(e,f)$. For $z\perp P$, $2K(z,u)=(m\cdot z)u$. Since $K(z,\cdot)$ is real self-adjoint, $m\cdot z$ is real, and $K(z,\cdot)$ acts on $P$ as $(m\cdot z)/2$ times its identity. Since this holds for all such $z$, it also implies $K(P,P^\perp,P^\perp)=0$. Let $r\in P^\perp$ denote the real component of $m$ in $P^\perp$. Write $A,B,C,F$ for $K(e,e,e),K(e,e,f),K(e,f,f),K(f,f,f)$. Comparing the $x^2,y^2,xy$ coefficients of $k_u=(x+i\tau y)l$ on $P$ gives

    A=(2+τ⁻²)C,             F=(2+τ²)B,
    m=(A+iτB)e+(F−iC/τ)f+r.

Define $b=u\cdot m=(3+\tau^{-2})C+i\tau(3+\tau^2)B$. In particular $b=0$ is exactly $B=C=0$.

### Spectral restriction for b nonzero

The matrix $T_u=3m\otimes u-7u\otimes m$ has rank at most two. Its possible nonzero eigenvalues are the roots

    λ±=−2b ± sqrt(25b²−21(u·u)(m·m)).

This follows by writing the two-column product with image in $\mathrm{span}(u,m)$ and applying $\det(I+XY)=\det(I+YX)$; it also applies when $u,m$ are dependent. On homogeneous degree-three polynomials the eigenvalues of $(T_uh)\cdot\nabla$ are sums of three eigenvalues of $T_u$, with repetitions allowed. This follows by triangularizing $T_u$ over $\mathbb C$. By (2) the nonzero $g$ is an eigenvector with eigenvalue $15b$. For $b\ne0$, there must therefore be nonnegative integers $p,q$, $1\le j=p+q\le3$, such that

    (p−q) sqrt(25b²−21(u·u)(m·m)) = (15+2j)b.

In particular $p\ne q$ and

    (u·u)(m·m) = κ b²,    κ = [25 − ((15+2j)/(p−q))²]/21 ≤ −8/7.   (3)

The last inequality uses $|p-q|\le j\le3$.

If $BC\ne0$, take imaginary parts in (3). Since $u\cdot u=1-\tau^2$ and $\mathrm{Im}(m\cdot m)=2(\tau-\tau^{-1})BC$, the required constant is

    κ = −(1−τ²)²/[(3τ²+1)(3+τ²)].

Its absolute value is at most $1/3$, impossible. If $B=0$ and $C\ne0$, then $b^2>0$ while $m\cdot m=A^2-C^2/\tau^2+\|r\|^2>0$ and $u\cdot u\ge0$. This also contradicts (3). These contradictions include $\tau=1$.

In the remaining nonzero case $C=0$, $B\ne0$, put $R=\|r\|$ and $F=(2+\tau^2)B$. The possible eigenvalues of $T_f$ are $6B$, zeros, and roots of $z^2+4Fz+21R^2$. To see this, $T_f$ vanishes on the orthogonal complement of $e,f,r$. On their span its matrix in the ordered orthonormal frame $e,f,r/R$ is

    [    6B       0      0 ]
    [ −10iτB    −4F    −7R ]
    [     0      3R      0 ].

When $R=0$, omit the last row and column. For $B>0$, the roots of the quadratic have nonpositive real parts. Every sum of three eigenvalues has real part at most $18B$, strictly smaller than $15F$. For $B<0$ the bounds reverse and again exclude $15F$. Equation (2) with $v=f$ is contradicted.

### The zero branch and converse

We conclude $B=C=0$. Now $m=r$ is real. Taking real and imaginary parts in $u\cdot k=(u\cdot h)(m\cdot h)$ for real $h$ gives the same divisibility identities for $e,f$, both with linear factor $m\cdot h$. By the converse in (1), both $e^\flat\otimes D$ and $f^\flat\otimes D$ satisfy the symbol equation. Apply the real theorem to each nonzero real or imaginary part of $D$. This shows $e,f\in U$, $D\in\mathrm{Sym}^3U_\mathbb C^*$ and $m=0$. This reasoning also covers $r=0$ directly. Conversely the support conditions annihilate each original term. This proves the classification.

## Finite type and analyticity

Fix a support-dimension stratum $\dim\mathrm{im}(K)=s$. It is a real analytic manifold, locally parametrized by the graph coordinates of the support $s$-plane and a full-support cubic on that plane. The support of a constant-rank tensor is recovered analytically in such a chart by a nonzero product minor. For any tangent cubic $D$ and $v\in U$, differentiating $K(v,v)=0$ along a moving local radical section gives $D(v,v)=0$. This extends to complexified tangent amplitudes. The theorem therefore excludes every nonzero complex characteristic for the quartic system in these charts. In particular, at full support one can use the original cubic coordinates directly.

Here are details of the finite-type conclusion. Suppose the base dimension is $n>0$, the chart dimension is $N>0$, and the principal symbol at the fixed point is an $M$-by-$N$ matrix $L(\xi)$ of linear forms in $\xi\in\mathbb C^n$. Its maximal minors have no common nonzero complex zero. Their ideal contains a homogeneous regular sequence of $n$ degree-$N$ linear combinations of those minors. Indeed the ideal is primary to the homogeneous maximal ideal in $R=\mathbb C[\xi]$. At each successive choice of fewer than $n$ members of a regular sequence, no minimal prime of its ideal contains all the minors. Generic linear combinations avoid the finite union of those primes. The quotient by the resulting complete intersection has Hilbert series $(1+t+\cdots+t^{N-1})^n$, hence is zero in degrees greater than $n(N-1)$.

Each maximal minor annihilates the graded module $\mathrm{coker}(L(\xi)^T:R(-1)^M\to R^N)$ by the adjugate identity. The module is generated in degree zero, so its degree-$j$ component vanishes for $j>n(N-1)$. The dual of that component is precisely the order-$j$ prolonged symbol, the symmetric $j$-derivative arrays satisfying all homogeneous prolongations of the first-order equation. Thus the prolonged symbol is injective at

    j = n(N−1)+1.

Differentiating the analytic quasilinear system $j-1$ times gives linear equations for the order-$j$ derivatives with this injective matrix and an analytic right-hand side in the lower jets. Locally choose an invertible column-rank minor to express those derivatives analytically in lower jets. The vector of derivatives up to order $j-1$ then satisfies a determined analytic first-order system. Along a straight segment from any base point, it solves an ordinary differential equation with analytic dependence on the initial jet, the segment parameter and its direction, which proves real analyticity and local uniqueness from its jet of order $j-1$. Charts of dimension zero and base dimension zero are immediate separately.

This classification and finite-type bound do not exclude nonconstant analytic solutions entirely contained in the exceptional set of the full first-jet map.
