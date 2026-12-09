# Rigidity of quartic solutions with fully symmetric spatial derivative

Let V be finite-dimensional Euclidean space, Ω connected and open, and C a continuously differentiable symmetric cubic field solving the quartic midpoint equation. Assume that J = dC is symmetric in all four slots at every point of Ω, including its spatial derivative slot. This includes cubic fields given by the third derivative of a scalar potential of class C⁴.

**Theorem.** Under these assumptions C is constant, with no constraint on the ranks of C or dC.

Fix a point, and for any h set A=C(h,·,·) and B=J(h,h,·,·), regarded as self-adjoint operators. Full symmetry turns the quartic equation into

    2 A B h + B A h = 0.

Pairing with h gives ⟨C(h,h),J(h,h,h)⟩=0. Differentiation of this identity in the direction of an arbitrary input vector, still at the same spatial point, yields

    2 A B h + 3 B A h = 0.

Subtract the original vector equation to obtain B A h=0 and then A B h=0. Differentiating the vector identity C(h,J(h,h,h))=0 with respect to h gives C_{J(h,h,h)}+3AB=0 as operators. Since the first operator is self-adjoint, AB=BA.

Now fix a spatial point p and vector h. On a short interval containing zero put A(t)=C(p+th)_h; then A'(t)=B(t)=dC(p+th)_{hh}. At every time, A(t)B(t)=B(t)A(t) and A(t)B(t)h=0. The times where A has locally constant rank form a dense open set: in any open interval choose a point of maximal rank and retain a smaller interval where a witnessing minor stays nonzero. At such times B maps ker A to im A by differentiating the constant-rank constraint. Commutation shows that B also preserves ker A. Therefore B vanishes on ker A, so im B is orthogonal to ker A. Since Bh lies in both spaces, Bh=0. Continuity extends this to every t. Applying at zero and varying h gives J(p)(h,h,h,·)=0 for all h. Polarization gives J(p)=0. Finally connected openness and dC=0 imply C is constant.

The argument works with C¹ spatial regularity. The matrix calculation uses ordinary real symmetric operators and does not require the sixth midpoint jet. The registered midpoint premise supplies total symmetry in the three cubic slots only. This theorem therefore cannot replace a proof for arbitrary registered fields.
