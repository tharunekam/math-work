# Fixed support for cubics with ordinary nonisotropic nodes

Let a real homogeneous cubic f on a Euclidean space of dimension r have gradient F. Set H(x)=DF(x), and extend the inner product bilinearly to complex vectors. Suppose the complex projective singular locus is finite and every singularity is an ordinary double point with nonisotropic representative. For r≥3 every real linear operator M satisfying

    5〈M F(x),F(x)〉 − 2〈H(x) Mx,F(x)〉 = 0  for all x

is skew-adjoint. This holds with any number of nodes and any incidence relations between them. The smooth case follows from [the regular sequence argument](NonsingularActiveCubic.md).

## The local equation at a node

Write p for a singular representative, H for H(p), and W=p⊥. The symmetric matrix H has kernel ℂp and restricts to an invertible self-adjoint operator on W. The linear term at p in the quartic gives 〈H Mp,Hv〉=0 for every v. Nondegeneracy on W gives Mp=λp. Let A be the W-component of M restricted to W.

For x=p+εv with v∈W one has F(x)=εHv+O(ε²) and H(x)Mx=ε(HMv+λHv)+O(ε²), using H(v)p=Hv. At order two put w=Hv. The quadratic identity on W is

    5〈Aw,w〉 − 2〈HAH⁻¹w,w〉 − 2λ〈w,w〉 = 0.

Taking the trace of its symmetric matrix gives 3 tr(A)=2(r−1)λ. Since tr(M)=tr(A)+λ, every node has the same eigenvalue λ=3 tr(M)/(2r+1). If the nodes span the entire vector space, M=λI. Substitution in the original equation and H(x)x=2F(x) yield λ‖F(x)‖²=0 for every real x, hence λ=0 for any nonzero f.

## Interpolation on a proper span

Suppose instead that the complex vector space spanned by the nodes has dimension s<r. Write Z for the reduced set of nodes inside its projective span. We prove that Z imposes independent conditions on homogeneous forms of degree r−3. For a single point this is immediate.

The restricted components of F are quadrics with finite base locus Z. Successively choose s−1 linear combinations that cut a finite complete intersection Y in the span ℙ^(s−1). At each stage a generic combination avoids all remaining positive-dimensional components because none is contained in the base locus. The Hilbert series of the homogeneous coordinate ring of Y is (1+t)^(s−1)/(1−t). Its Hilbert function attains the length of Y at degree s−1. Consequently it already interpolates arbitrary values on Z there. This suffices if s≤r−2, by multiplication with a linear form nonzero on all nodes and extension from the span.

For s=r−1 we need degree s−2. If Z is a proper subscheme of Y, let R be its residual, of positive length. The residual formula for a finite complete intersection gives length(Z)−h_Z(s−2)=h_Y(0)−h_R(0)=0. This works for nonreduced Y as well. [Trung and Valla, Proposition 3.1](https://archive.mpim-bonn.mpg.de/id/eprint/3773/1/preprint_1993_71.pdf)

For r≥4 the possibility Z=Y leads to a contradiction. The restricted cubic f on the hyperplane lies in the saturated ideal of this reduced complete intersection, so write it as Σ ℓᵢQᵢ with linear ℓᵢ and the chosen quadrics Qᵢ. At each node its differential vanishes and the differentials of the Qᵢ are independent on the hyperplane in an affine projective chart. Hence every ℓᵢ vanishes on the nodes. They span the hyperplane, forcing every ℓᵢ to vanish identically there. Thus f has the hyperplane as a factor. The intersection of the hyperplane with the residual quadric is singular for the cubic and has dimension at least r−3≥1, against finiteness. For r=3 the two-node hyperplane case can occur for a line times a conic. The separate [complete ternary calculation](../ternary-support/TernarySupportRigidity.md) covers every real full-support ternary cubic. The hypotheses imply full support, since a nonzero radical vector of a cubic is a singular point with zero Hessian.

## Applying residual duality to the eigenvector quadrics

For r≥4 we have now proved the asserted interpolation whenever the node span is proper. In ℙ^r, form X from the r quadrics Fᵢ(x)−t xᵢ. Its intersection with t=0 is supported on Z. At each point of Z the Jacobian of these equations includes the columns of H(p) and −p. Together they have rank r, so the point is an isolated reduced point of X. Every positive-dimensional projective component would meet t=0. Thus X is a finite complete intersection with saturated homogeneous ideal I, and it decomposes into the reduced points at infinity and their residual scheme away from infinity.

Modulo I, cubic symmetry and F=tx give t²〈Mx,x〉=0. Therefore the quadratic 〈Mx,x〉 vanishes on the residual away from infinity, including its scheme structure. Since Z imposes independent conditions in degree r−3, the Cayley–Bacharach theorem for r quadrics implies that this quadratic vanishes on all of X. A homogeneous quadratic in I is a constant linear combination of the defining quadrics. Comparing its t xᵢ coefficients makes all constants zero. This proves skew-adjointness. [Trung and Valla, Theorem 3.2 with d=r](https://archive.mpim-bonn.mpg.de/id/eprint/3773/1/preprint_1993_71.pdf)

## From the algebra to the midpoint field

On a constant-support-rank neighborhood let the restricted cubic have only ordinary nonisotropic projective singularities, with smooth cubics allowed. This condition is open in the coefficients since an isotropic singular point or a singular point of Hessian rank ≤r−2 is detected by a closed projective incidence. Every ordinary point is isolated. The normal quartic and the [projector argument](MovingPlaneRigidity.md) make the projector a Killing tensor. Its constant trace and constant squared norm force it to be parallel.

At an ordinary nonisotropic node p the determinant of the Hessian is nonzero as a polynomial. In orthonormal complex coordinates ending with a unit representative of p, evaluate H(p+εv) at v∈W. Its transverse block is H|W+O(ε), its last column above the diagonal is εHv, and its last diagonal entry is zero. Its determinant begins with −ε² det(H|W)〈v,Hv〉, a nonzero coefficient for some v. A nonzero real determinant polynomial is nonzero on a real open set. For a fixed normal n, the active output of the midpoint equation gives C(v,T(v,v))=0 with T=DC[n]. Generic Hessian invertibility followed by polynomial identity and polarization gives T=0. In the smooth case the same invertibility follows from the independence of the gradient coordinates. Hence every constant normal vector annihilates the field derivative and every differentiated cubic slot. Positive codimension supplies the fixed nonzero direction in W100 H2.H1.

JD Jones provided the original midpoint rigidity theorem and its quartic jet equation. This is a paper proof for an additional class of active cubics. The cubic-surface case includes the four-node Cayley cubic. The unrestricted theorem and its Lean submission have their own verification record.
