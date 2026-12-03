# Two reductions of the mixed-symmetry smooth problem

These are necessary conditions for a smooth solution of (9.2). Neither statement proves the full target.

At a fixed base point write k(h)=K(h,h), T=DK, L(h)x=Tₓ(h,h), M(h)v=Tₕ(h,v), p=Lᵀh, b=Lh, q=5p−2b and s=〈h,p〉=〈h,b〉. Then dp=3Lᵀ and ∇s=p+3b. The first quartic equation and its contraction with h are

    dk[b]=(4M−5L)k,                       〈k,q〉=0.

## The real vector null cone of the cubic

Let X={h:k(h)=0}. Differentiating the scalar relation in the velocity h gives dk[q]=−(dq)ᵀk, since dk=2K(h,·) is self-adjoint. Thus local flows of both b and q preserve X: along either flow k satisfies a homogeneous linear ODE in its value. Differentiate the scalar relation in every base direction x. At h∈X this gives 〈Lx,q〉=0. All the second-derivative terms were paired with k=0. Hence Lᵀq=0 on X. On X the following statements hold:

    dp[q]=0,      〈p,q〉=|q|²/5,      〈b,q〉=0,      〈q,h〉=3s.

If X has a nonzero real element, there must be a nonzero simultaneous real zero of k and p. Otherwise |p| has a positive minimum on the compact set X intersected with the unit sphere. Homogeneity then makes each nonempty intersection X∩p⁻¹(u) compact. On that set use the local q-flow at the extrema of 〈u,h〉. Its derivative is |q|²/5, so both extreme points have q=0, hence s=〈u,h〉=0. Therefore s vanishes throughout X. Differentiate s along the b-flow within X: 0=(p+3b)·b=(17/5)|b|² there. Thus b=0 on X, and then ds[q]=|q|²/5 on X gives q=0, hence p=0, contradicting the absence of a nonzero common zero. This proves the claim without assuming that X is a manifold.

## Regular complex cubic gradients

Suppose k₁,…,k_d have common affine zero only at the origin over the complex numbers. Then they are a homogeneous regular sequence of quadratics in ℂ[h₁,…,h_d]. Exactness of the Koszul complex gives the following precise reduction of the scalar relation k·q=0 for cubic q:

    q(h) = A(h) k(h),     where A is skew-symmetric with linear-form entries.

These coefficients are unique, since the next Koszul syzygies have total degree six whereas this syzygy has total degree five. They can be taken real by uniqueness and conjugation. With r=〈h,q〉=3s one recovers the full derivative tensor by polarizing

    p=(9q+2∇r)/51,                 b=(5∇r−3q)/51.

The vector quartic is dk[b]+7Lk−2(db)k=0, since db=L+2M. Using L=(dp)ᵀ/3 and (dq)ᵀk=−(dk)q then transforms it into

    15(dk)∇r−72(dk)q−16 Hess(r)k+18(dq)k=0.

This replaces the original derivative array by d·binomial(d,2) scalar unknowns in A. The remaining vector identity has not been shown to annul all of them in this generality.
