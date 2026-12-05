# Midpoint rigidity in arbitrary ambient dimension at essential dimension at most two

Let Ω be a connected open set in a real Euclidean space E, and C a smooth field of symmetric cubic forms on Ω satisfying the quartic equation Q_C(DC)=0 defined in OrthogonalCubicRigidity.md. At x, let U(x) be the span of the products C(x)(v,w), and let N(x)=U(x)⊥. If dim U(x)≤2 throughout Ω, then C is constant. This allows the planes, tensor rank and cubic type to vary. The argument uses the separately proved planar theorem in PlanarCubicRigidity.md.

The indices of a cubic outside U vanish by symmetry. Work first on an open set of constant rank two, write U=U(x), N=U⊥ when computing at x, and let P be the orthogonal projector onto U. It is smooth locally: choose two product columns independent at x in a fixed ambient basis, write their matrix as V, and use P=V(VᵀV)⁻¹Vᵀ on the neighborhood where they remain independent. Differentiating P²=P and P*=P shows dP_l swaps U and N and is self-adjoint. Write M_l n=dP_l(n) for n∈N. Since C=C(P·,P·,P·), its directional derivative J_l=DC[l] has no entries with two or three normal slots, and

    J_l(n,u,v) = C(M_l n,u,v),      n∈N, u,v∈U.

Here three arguments denote scalar cubic entries, while two arguments denote vector products through the inner product.

## How the active plane can move

Set F(v)=C(v,v) for v∈U. In the quartic equation substitute z=v+t n and project the output onto another normal n′. The coefficient of t is −4⟨C(M_n n′,v),F(v)⟩; all other terms either have two normal cubic slots or vanish after normal projection. Thus for s=M_n n′ the directional derivative of ‖F(v)‖² along s is zero for every v. For every fixed v the polynomial ‖F(v+hs)‖² is constant in h. Its order-four coefficient yields C(s,s)=0 and the order-two coefficient then yields C(s,v)=0. Since s∈U and the annihilator of the cubic is U⊥, s=0. Consequently dP_n=0 for every n∈N.

Now hold n∈N fixed and define the map M:U→U by Mv=M_v n. The constant coefficient of the same normal-output quartic, with output n, is

    5⟨MF(v),F(v)⟩ − 4⟨C(Mv,v),F(v)⟩ = 0.

We show M is skew-adjoint. Use orthonormal coordinates on U and complexify the resulting polynomial identity with the bilinear extension of the inner product. If the discriminant of the binary cubic is nonzero, the two coordinates F₁,F₂, being its partial derivatives divided by three, have no common projective complex zero. The cubic H(v)=det(v,F(v)) is nonzero: in coordinates (p,q,r,s) its coefficients are q, 2r−p, s−2q, −r, which vanish simultaneously only for the zero cubic. Choose the second basis vector with H(e₂)≠0, so H(1,t) has degree exactly three. Modulo H(1,t), F=F₁v for v=(1,t). By cubic symmetry the displayed quartic identity reduces to F₁²⟨Mv,v⟩=0 in that quotient. The polynomials F₁ and H are coprime since a common complex root would also kill F₂. Thus H divides the quadratic ⟨Mv,v⟩. That quadratic vanishes, proving skew-adjointness. This argument includes repeated roots of H.

If the discriminant vanishes, the nonzero binary cubic has a repeated real factor; full support rules out a pure cube. Rotate and rescale to C=(p,1,0,0), meaning p x³+3x²y. Write M in column order (a,b,c,d). The coefficients of x⁴,x³y,x²y²,xy³ in the same normal-output identity are

    (p²−4)a + pb + 5pc + 5d = 0,
    8pa + 2b + (6−4p²)c − 4pd = 0,
    12a − 12pc − 8d = 0,
    −8c = 0.

They imply c=0, d=3a/2, b=−pa and (7/2)a=0. Thus M=0 in this case.

For w=u+n, dP_n=0 and the skew property give ⟨dP_w(w),w⟩=2⟨M_u n,u⟩=0. The projector is therefore a Euclidean Killing tensor. In fixed orthonormal coordinates this reads ∂ᵢPⱼₖ+∂ⱼPₖᵢ+∂ₖPᵢⱼ=0 by polarization. Taking its trace gives 2 div P+grad tr P=0. The trace is two, so div P=0. Differentiating the Killing equation and contracting gives ΔP=0. Finally ‖P‖² equals tr(P²)=2. Applying the scalar Laplacian to this constant gives 2∑ᵢⱼₖ(∂ᵢPⱼₖ)²=0. Hence dP=0 and the active plane is fixed on each sufficiently small ball.

## The tensor on a fixed plane

On such a ball C takes values in Sym³(U*) for one fixed U. On each affine slice parallel to U the restriction satisfies exactly the two-dimensional quartic equation, so the planar theorem gives DC[v]=0 for v∈U.

For n∈N set T=DC[n], a symmetric cubic on the same U. The coefficient of t in the U-output equation tested at v+tn gives

    C(v,T(v,v)) − 2T(v,C(v,v)) = 0.

Pairing with v gives ⟨C(v,v),T(v,v)⟩=0. Differentiating this polynomial identity with respect to v gives C(v,T(v,v))+T(v,C(v,v))=0. The two vector equations force C(v,T(v,v))=0 for all v. Some multiplication operator L_v:w↦C(v,w) on U is invertible: at a maximizing unit vector normalize the coefficients to (1,0,b,c). For b≠0 the first coordinate vector works. If b=0, full support forces c≠0, and the sum of the two basis vectors works. Invertibility therefore holds on a nonempty open subset. The vector polynomial T(v,v) vanishes there, hence everywhere, and polarization gives T=0. This kills the normal derivatives as well.

Finally the locally constant rank locus is dense, since a maximum-rank minor stays nonzero near its center in any prescribed open subset. Rank zero is immediate. A rank-one symmetric cubic is a multiple of a pure cube, so the constant-rank argument of OrthogonalCubicRigidity.md applies on each open rank-one stratum. We have proved DC=0 on a dense open set. Smoothness and connectedness finish the proof.

The first-jet midpoint equation is due to JD Jones. This active-plane argument and the certificate for its normal-output identity were developed on the W100 research branch. The proof here is mathematical; the complete differential argument is not yet formalized in Lean.
