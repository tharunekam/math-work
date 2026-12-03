# Rigidity of every affine field satisfying the quartic identity

**Theorem.** Let V be a finite-dimensional real inner-product space. On a nonempty open subset of V, let K(x)=K₀+Dₓ, where D is linear in x and the cubic of K is totally symmetric in its three tensor slots. If K satisfies the fourth-order identity (9.2) of arXiv:2609.07551 at every point and direction, then D=0. In particular the local midpoint invariance of Conjecture 9.1 forces an affine K to be constant. For a general smooth K the argument also proves DK=0 at every point where K=0.

## 1. Identities for the linear coefficient

Define T(a;i,j,k)=〈Dₐ(i,j),k〉. The variables after the semicolon are symmetric by differentiation of the cubic symmetry. At a fixed h the quartic identity is affine in the base point. Since it vanishes on an open set, its linear coefficient vanishes in every direction x:

    2 Dₓ(h,Dₕ(h,h)) + 5 D_{Dₓ(h,h)}(h,h) − 4 Dₕ(h,Dₓ(h,h)) = 0.        (1)

All subsequent identities use T on all of V and require no global hypothesis on the original domain. Fix h temporarily and define

    L=L(h): x ↦ Dₓ(h,h),       M=M(h): v ↦ Dₕ(h,v),
    b=b(h)=Lh,                 p=p(h)=Lᵀh,               q=5p−2b.

Here M is self-adjoint and Mh=b. The derivative of L in the argument h is dL[v]x=2Dₓ(h,v), so (1) says

    dL[b]=4ML−5L².                                                    (2)

Pairing (1) with h gives 〈Lx,5p−2b〉=0 for every x, by cubic symmetry. In particular

    Lᵀq=0,     5〈p,b〉=2|b|²,     〈p,q〉=|q|²/5,     〈h,q〉=3s,          (3)
    s(h)=〈p,h〉=〈b,h〉,     dp=3Lᵀ,     db=L+2M,     ∇s=p+3b.

The derivative of p follows from 〈p(h),x〉=T(x;h,h,h). The scalar identities follow from b∈image L and therefore 〈q,b〉=0. They imply |b|≤(5/2)|p| and |q|≤5|p|, including when p=0. In particular dp·q=0.

## 2. Every real zero is a double zero in every pair of slots

Put Z={h:p(h)=0}. Fix z∈Z and evaluate (2) and (3) there. Then b=q=0 and 5L²=4ML. Differentiating Lᵀq=0 at z gives

    15(Lᵀ)²−2LᵀL−4LᵀM=0,

since dq=15Lᵀ−2L−4M and the differentiated factor Lᵀ multiplies q(z)=0. The transpose of 5L²=4ML gives 5(Lᵀ)²=4LᵀM. Hence 5L²=LᵀL. In particular L commutes with the positive self-adjoint LᵀL. If LᵀL had an eigenspace of eigenvalue μ>0, the restriction of L/√μ to that invariant eigenspace would be an isometry whose square equals I/5. Its square must preserve norms, so this is impossible. Thus L(z)=0.

Now dp(z)=0. Since |b|≤(5/2)|p| and b(z)=p(z)=0, differentiation along every line through z gives db(z)=0. The identity db=L+2M gives M(z)=0 as well. Therefore

    T(a;z,z,w)=0,                 T(z;z,v,w)=0                        (4)

for all a,v,w. In particular Z is linear: if z,w∈Z, each coefficient of the cubic p(sz+tw), including both mixed coefficients, vanishes by the double-zero property.

## 3. Every real zero annihilates T in all four slots

Fix a unit z∈Z and write V=ℝz⊕H orthogonally. If H has dimension zero, (4) already gives T=0. For y∈H define U(a;i,j)=T(a;z,i,j) for a,i,j∈H. In particular U is symmetric in i,j. Use the inner product to define vectors P=P(y), B=B(y), v=v(y) and an operator N=N(y) on H by

    〈P,a〉=U(a;y,y),        〈B,w〉=U(y;w,y),         v=D_z(y,y),
    〈Na,w〉=U(a;w,y).

Identity (4) puts v in H. We have Ny=B, Nᵀy=P and dP(y)[a]=2Nᵀa. For h=tz+y, block rows and columns in the order z,H give the following polynomial identities in t. Subscript 0 denotes a term independent of t.

    L_zz=0,        L_zH=Pᵀ,      L_Hz=v,           L_HH=2tN+L₀,
    M_zz=0,        M_zH=Bᵀ,
    p_z=〈v,y〉,    p_H=3tP+p₀,   b_z=〈P,y〉,       b_H=t(v+2B)+b₀.  (5)

For example, L_zz=T(z;z,h,h)=0 by (4), and L_Hz=D_z(h,h)=D_z(y,y). Expanding b=Lh and p=Lᵀh gives their displayed blocks. All blocks use the same fixed orthogonal decomposition even when differentiating L.

Since L_zz is the zero function of h, the zz component of (2) gives 4〈B,v〉=5〈P,v〉. The z component of Lᵀq=0 is 〈v,q_H〉=0. Its coefficient of t gives

    15〈P,v〉−2|v|²−4〈B,v〉=0.

Combining these equations yields 〈P,v〉=|v|²/5 and 〈B,v〉=|v|²/4. Consider the homogeneous cubic g(y)=T(z;y,y,y) on H. If it is nonzero, some maximum of |g| on the unit sphere has g≠0. There its gradient 3v is parallel to y, and 〈v,y〉=g(y)≠0. But 〈P,y〉=〈B,y〉 from the definition of U, giving 〈P,v〉=〈B,v〉 and a contradiction. Therefore g=0. Polarization gives T(z;H,H,H)=0. Together with (4), this proves D_z=0, hence v=0 for every y.

To eliminate U, continue with this same z. The zH row of dL[b] transposed is dP(y)[b_H]=2Nᵀb_H because L_zH depends only on y. Taking the coefficient of t in that row of (2), using v=0 and (5), gives

    4NᵀB=8NᵀB−10NᵀP,                Nᵀ(5P−2B)=0.                      (6)

The H component of Lᵀq is P q_z+(2tN+L₀)ᵀq_H. Here q_z is independent of t and q_H=t(15P−4B)+q₀. The coefficient of t² gives Nᵀ(15P−4B)=0. Comparing with three times (6) shows NᵀB=0. Since B=Ny this gives |B|²=0. This holds for all y∈H. The cubic f(y)=〈P,y〉 equals 〈B,y〉=0. Its gradient is P+2B, hence P=0. Polarization in the last two slots of U gives U=0. In conjunction with (4) and D_z=0 this yields

    T(z;.,.,.)=0                  and                  T(.;z,.,.)=0.    (7)

Rescaling gives (7) for every z∈Z, including zero.

## 4. Restriction to the orthogonal complement and compact fibers

Let W=Z⊥. By (7) the tensor T is the extension by zero of its restriction to W, and a product Dₐ(u,v) with a,u,v∈W lies in W. Thus (1) holds intrinsically on W, with p on W equal to the original p restricted to W. Its only zero on W is zero, since W∩Z={0}. If W={0}, T=0 already. Otherwise |p| has a positive minimum c on the unit sphere of W, giving |p(h)|≥c|h|³ there by homogeneity. Every nonempty fiber F_u of the restricted polynomial p is therefore closed and bounded, hence compact.

The polynomial vector field q on W admits a local integral curve through each point. Along each such curve dp·q=0 preserves p and the curve remains in its original fiber. The fiber is compact, so the curve can be continued in both time directions; the extremum argument below already needs only local existence. On F_u consider the linear functional h↦〈u,h〉. At a maximum or minimum its derivative along the local two-sided q-curve is zero. By (3) that derivative equals 〈u,q〉=|q|²/5, so q vanishes at each extremum. Then 3〈u,h〉=〈h,q〉=0 there by (3). Both extreme values are zero, hence 〈p(h),h〉=0 throughout W. Its gradient p+3b vanishes on W. Substitution into 5〈p,b〉=2|b|² forces b=0 and p=0 everywhere. Polarizing the last three slots of 〈p(h),x〉=T(x;h,h,h) gives T=0 on W. By (7) it vanishes on all of V.

## Smooth zero-point corollary and scope

If a smooth field satisfies (9.2) identically and K(x₀)=0, differentiate (9.2) in the base-point direction x at x₀. Terms involving second derivatives of K are multiplied by K(x₀) and vanish. What remains is exactly (1) for T(a;i,j,k)=〈(DₐK)(x₀)(i,j),k〉. The theorem gives DK(x₀)=0. At a general point the terms involving the second derivatives persist. The proof above does not establish constancy of an arbitrary smooth field with nonzero values.

Source for the necessary obstruction and the nonlinear conjecture: arXiv:2609.07551, Section 9, Theorem 9.2 and Conjecture 9.1.
