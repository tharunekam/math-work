# Orthogonal sums and the Hessian of an essential ternary cubic

Use the real Euclidean quartic and notation of [the fixed-normal calculation](MovingPlaneRigidity.md). Write F(x)=C(x,x). At a regular support plane the scalar normal equation has the form

    5〈MF,F〉−4〈C(Mx,x),F〉=0.

Suppose the active cubic is an orthogonal sum on U=U₁⊕U₂, essential on each summand. Write x=u+v and M in blocks Mᵢⱼ. The terms of bidegree (3,1) reduce to 〈C₁(M₁₂v,u),F₁(u)〉=0. Indeed the first term of the quartic has only the bidegrees (4,0), (2,2), (0,4). For each v the displayed equation makes the derivative of ‖F₁(u)‖² in direction w=M₁₂v vanish for every u. This norm is constant on each entire line u+tw. Its quartic coefficient gives C₁(w,w)=0, then its quadratic coefficient gives C₁(u,w)=0 for every u. Essentiality forces w=0. Bidegree (1,3) gives M₂₁=0 as well. Restriction to each summand now recovers exactly its scalar normal equation for Mᵢᵢ. Induction gives the result for any finite number of summands.

Hence if each summand forces skewness, the whole cubic forces skewness. The support projector is parallel on any constant-rank patch with this property, by the Killing tensor calculation. The decomposition is needed only at individual points and need not be chosen continuously. If the Hessian determinant of each block is a nonzero polynomial, the product of these determinants is again nonzero. The same normal derivative argument makes every constant transverse vector annihilate the field derivative. Examples include arbitrary orthogonal sums of smooth blocks, blocks with only nonisotropic ordinary nodes, and full-support blocks of dimension at most three. Some sums have positive-dimensional singular sets. No intrinsic constancy theorem for arbitrary ternary fields is used here.

## A direct real Hessian argument in dimension three

For a real essential ternary cubic f, its Hessian H(x), a symmetric matrix depending linearly on x, has rank three for some x. Suppose its maximal rank is two, and diagonalize one rank-two member A to diag(α,β,0) in orthonormal coordinates, with αβ nonzero. For every B=H(x) the determinant of A+tB vanishes identically. The linear term gives B₃₃=0. The quadratic term then gives αB₂₃²+βB₁₃²=0. As polynomials in x the linear forms B₂₃ and B₁₃ must be proportional or both zero. This follows by factoring over ℂ, or by definiteness if α and β have the same sign.

The range of H(e₃) is now contained in a fixed line orthogonal to e₃, since H(e₃)x=B e₃. If H(e₃)=0 the cubic has a radical vector. Otherwise rotate the first two coordinates to u,v so that H(e₃) is a nonzero multiple of the square of the u coordinate. Integrating ∂f/∂w in the last coordinate gives f=κu²w+P(u,v), κ≠0. The Hessian determinant is −(2κu)²Pᵥᵥ, so vanishing identically forces P=u²(au+bv). The cubic then depends on only u and κw+au+bv. This contradicts essentiality. If the maximal rank were one, every two nonzero rank-one Hessians would have the same image, since otherwise their sum would have rank two. The common orthogonal complement would lie in the radical. Rank zero makes f zero. This proves generic Hessian invertibility in all essential ternary cases without classification.

## Scope

The scalar equation has non-skew solutions in essential rank four and above. For the explicit singular quartic obstruction and its stronger coupled equation see [the two normal-output calculations](../midpoint-packaging/compact-f7/coupled-normal-quartic/RankFourCoupledNormalQuartic.md). The midpoint identity originates in JD Jones's work.
