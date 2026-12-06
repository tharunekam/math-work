# Orthogonal infinitesimal symmetries in the two normal equations

Let $E$ be a finite-dimensional real Euclidean space. Write $C,D$ for symmetric cubic tensors in product form, $F(x)=C(x,x)$, $G(x)=D(x,x)$, and $C_x v=C(x,v)$. Suppose a skew-adjoint map $M$ preserves $C$ infinitesimally, so that

    M C(u,v) = C(Mu,v) + C(u,Mv).

Then $C_x Mx=MF(x)/2$ and the scalar normal equation holds. Assume the other normal equation holds as well:

    C_x G − 2 D_x F + 2 C_x² Mx + 5 C_x MF − 2 C_(Mx) F = 0.

For an orthonormal basis set

    τ = Σ C(eᵢ,eᵢ),    L = Σ C(Meᵢ,Meᵢ),    T = Σᵢⱼ ‖M C(eᵢ,eⱼ)‖².

The following consequences allow arbitrary projective singularities.

1. The trace identity is $2T=〈τ,L〉$. For a harmonic cubic, $τ=0$ and $M$ vanishes on the span of all products $C(u,v)$. For full support this forces $M=0$, so the full-support zero-normal theorem gives $D=0$.
2. Every $v$ in the fixed space of $M$ satisfies $〈F(v),L〉=6Σᵢ‖M C(v,eᵢ)‖²$. In particular this quadratic form is positive semidefinite there.
3. Let $U$ be a real positive-frequency space of $M$ with frequency $ω$. If the product on $U×U$ has zero projection to frequency $2ω$, then $C(U,U)=0$ and $C(U,ker M)=0$. This holds for the largest frequency and for every frequency whose double is absent.
4. If the positive frequencies of $M$ contain no pair $ω,2ω$, the full-support joint kernel contains no nonzero such infinitesimal symmetry. More precisely, a surviving symmetry that acts nontrivially on the span of products requires some frequency $ω$ whose diagonal products have both nonzero fixed trace and nonzero doubled-frequency part.

## Gaussian pairings

Write $f(x)=〈F(x),x〉/3$ and $d(x)=〈G(x),x〉/3$. Their gradients are $F,G$. The orthogonal group $R_t=exp(tM)$ fixes $C$, and $F(R_t x)=R_t F(x)$. Thus $〈Mx,F(x)〉=0$ and $Mτ=0$. The differential operator $𝓛h=(Mx)·∇h$ is skew for every $R_t$-invariant Gaussian by differentiation of the change-of-variables formula. The same statement holds for vector-valued functions paired in the Euclidean inner product.

Pair the active-output equation with $Mx$ and integrate. The two terms involving $D$ have integral

    (1/2) E〈G,MF〉 − E〈𝓛G,F〉 = (3/2) E〈G,MF〉,

since $𝓛G=2D_x Mx$ and $𝓛F=MF$. For a standard Gaussian $X$, the last expectation vanishes by integration by parts applied to $∇d=G$. Indeed $div(MF)=tr(M Hess f)=0$ and $〈X,MF〉=−〈MX,F〉=0$. It also vanishes for the same Gaussian translated by any $v$ in $ker M$, since $M(X-v)=MX$.

The two terms involving $C_x² Mx$ and $C_x MF$ contribute one half and five halves of $E‖MF‖²$, respectively. The remaining equation is

    3 E‖MF‖² = 2 E〈F,C(MX,MX)〉.                                      (1)

For a centered standard Gaussian the fourth-moment formula gives

    E‖MF‖² = 2T + ‖Mτ‖² = 2T,
    E〈F,C(MX,MX)〉 = 〈τ,L〉 + 2Σᵢⱼ〈C(eᵢ,eⱼ), C(Meᵢ,Meⱼ)〉.

Write $c(u,v,w)=〈C(u,v),w〉$ and let $A_j$ apply $M$ in slot $j$. Each $A_j$ is skew as an operator on the tensor Hilbert space. They commute and $(A_1+A_2+A_3)c=0$. Permutation symmetry gives $‖A_j c‖²=T$ and $〈A_i c,A_j c〉=-T/2$ for distinct indices. The sum over $i,j$ in the second line is $〈c,A_1 A_2 c〉=T/2$. Substitution in (1) gives the trace identity.

For $v$ in $ker M$, replace $X$ by $X+tv$ in (1) and take the coefficient of $t²$. One has $MF(v)=0$ and the left coefficient is $12Σᵢ‖M C(v,eᵢ)‖²$. The right coefficient is $2〈F(v),L〉$. This proves the identity on the fixed space.

## Doubled frequencies and the maximal frequency

The complexification of $U$ is the sum of frequencies $+ω,-ω$, corresponding to the eigenvalues $+iω,-iω$ of $M$. Equivariance of $C$ adds the input frequencies. The only possible output frequencies on $U×U$ are zero and $±2ω$. If the doubled-frequency output vanishes, $F(u)$ lies in the fixed space for every real $u$ in $U$. Differentiating $F(R_t u)=F(u)$ once gives $C(u,Mu)=0$. Differentiating twice gives $C(Mu,Mu)=ω² F(u)$, using $M²u=-ω²u$.

Integrate the paired equation against the standard Gaussian on $U$, supported there as a measure on $E$. It is $R_t$-invariant. The $D$ terms have vanishing integral since $MF=0$ on its support. The remaining pairing is $-2ω² E‖F‖²=0$. Positivity and continuity give $F(u)=0$ everywhere on $U$. Polarization gives $C(U,U)=0$. For $z$ in $ker M$, equivariance puts $C(u,z)$ in $U$. Its pairing with arbitrary $u'$ in $U$ equals $〈C(u,u'),z〉=0$, giving $C(U,ker M)=0$.

For a real positive-frequency space $U_ω$ let $τ_ω$ be the trace of $C$ on that subspace. The trace is fixed by $M$, and $L=Σ_{ω>0} ω² τ_ω$ since $M/ω$ is orthogonal on $U_ω$. If $T>0$, the trace identity gives $L≠0$, hence some $τ_ω≠0$. For that same frequency the preceding argument forces a nonzero doubled-frequency output. When every double is absent, $L=0$ and the trace identity gives $T=0$.

These results concern the infinitesimal orthogonal symmetries of a cubic. The scalar and vector equations come from [JD Jones's normal-component quartic](../midpoint-packaging/compact-f7/coupled-normal-quartic/RankFourCoupledNormalQuartic.md). See [Symmetric cubic elimination](SymmetricCubicElimination.md) for the zero-normal result and [Anticommuting normals](AnticommutingNormal.md) for a different subspace of solutions. The Gaussian argument has a paper proof and awaits Lean formalization.
