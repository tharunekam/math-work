# No positive quadratic scalar multiplier at the zero cubic

Let the Euclidean dimension be at least three. At a base point with cubic value zero write the first jet as (T(a;b,c,d)), symmetric after the semicolon. Set (K(x)=T_x) for the purpose of testing unrestricted affine jets at zero. Polarization in (h) identifies the first derivative of the quartic equation there with the homogeneous quadratic map

    F_x(h)=2 T_x(h,b)+5 L²x−4 M Lx,
    Lx=T_x(h,h),    Mv=T_h(h,v),    b=Lh,    p=Lᵀh.

The second spatial derivative of the quartic vanishes on all these affine jets. There is **no real linear functional ℓ of F for which ℓ(F(T)) is a nonzero positive semidefinite quadratic form in T**. This applies even to dimension-dependent multipliers. It rules out one form of direct sum-of-squares certificate. It does not give a nonzero compatible jet; in fact the affine rigidity theorem shows that F(T)=0 forces T=0.

To prove the claim one can average over the orthogonal group. The average of a nonzero PSD quadratic form is nonzero: its trace in the standard inner product on derivative tensors is preserved and positive. The two following scalar functionals span the invariant ones on the ambient target (V^*\otimes V\otimes\operatorname{Sym}^4 V^*), with h a standard centered Gaussian:

    U=E_h tr(x↦F_x(h)),            V₀=E_h ⟨F_h(h),h⟩.

Indeed invariant tensors in six tensor slots are spanned by pairings of the six indices by the Euclidean metric (orthogonal invariant theory). Symmetry of the four velocity slots leaves only two types, according as the base and output slots are paired together or each with a distinct velocity slot. Wick's formula for U contains only the first type, and for V₀ contains both with a nonzero coefficient for the second. Independence of the scalar quadratics on the chosen jets also follows directly from the evaluations below.

For traceless T (every contraction of two slots is zero) put (N=\|T\|^2) and (w=\sum T_{abcd}T_{bacd}). Wick contraction gives

    U=2w,     V₀=22w−4N.

For the first formula the trace of the first term of F vanishes by tracelessness. The two cross-Wick pairings in each of the remaining terms give respectively 10w and −8w. For the second formula observe that ⟨F_h(h),h⟩=5⟨p,b⟩−2|b|². Tracelessness gives E⟨p,b⟩=6w and E|b|²=2N+4w, by the six cross-contractions of three Gaussian slots. Two of those six preserve the location of the distinguished derivative slot in the squared norm of b and four move it.

* A nonzero fully symmetric traceless T gives ((U,V₀)=(2,18)N). One example is the polarization of (operatorname{Re}(h_1+i h_2)^4).
* A nonzero traceless T with zero complete symmetrization gives ((U,V₀)=(-2/3,-34/3)N), since the squared norm of its symmetrization is ((N+3w)/4=0). An example in three dimensions is given by (p(h)=h\times\nabla(h_1h_2h_3)), with zero extension to higher dimension. Its components are harmonic (the derivative and cross-product contraction of the symmetric Hessian cancels). Also (h\cdot p=0), and its divergence is zero. Harmonicity annuls the internal cubic trace and zero divergence annuls the derivative-to-cubic trace.
* For a nonzero skew matrix Ω set (T_{abcd}=Ω_{ab}δ_{cd}+Ω_{ac}δ_{bd}+Ω_{ad}δ_{bc}). Then (p=3|h|²Ωh, b=-|h|²Ωh, V₀=-17(n+2)(n+4)\|Ω\|²). The last moment follows by the radial Gaussian moments or Wick's formula. For the trace contraction, the mixed trace (A_{ij}=\sum_a T_{aaij}) vanishes, and the pure cubic trace (D_{ij}=\sum_a T_{ijaa}=(n+2)Ω_{ij}). In this case Wick contraction gives (U=5\operatorname{tr}(D²)+2w): the first term of F has zero trace, and the internal pairing of M in the last term vanishes because A=0. Since h·p=0, (w=-N/3). Direct expansion gives (N=3(n+2)\|Ω\|²). Thus (U=-(n+2)(5n+12)\|Ω\|²).

For a PSD combination αU+βV₀ the three tests require

    α+9β≥0,     α+17β≤0,     α+cβ≤0,
    c=17(n+4)/(5n+12)<9.

The first two force β≤0. If β<0, the first and third require (9|β|≤α≤c|β|), an impossibility. Thus β=α=0. This proves the assertion after averaging. It also rules out a smooth linear multiplier of the quartic and its first two base derivatives giving a universally positive quadratic leading term at the zero cubic: on these affine jets E and its second derivative vanish identically at zero, and the homogeneous quadratic part comes only from F.
