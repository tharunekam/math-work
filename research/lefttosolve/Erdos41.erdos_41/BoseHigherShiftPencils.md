# Replicated triple patterns and complete higher correlations in affine cubic Bose pencils

Let E/F be cubic with |F|=q, θ∈E∖F, X=θ+F, S=X·X, and let λ be a nonscalar multiplicative shift. Write α=λ⁻¹, R=|S∩λS|. An upper site z in the fiber has z,αz in S. The ambient plane of monic quadratics is {w:L(w)=1}, where L extracts the θ² coordinate.

## Only q shifts can support a repeated three-site pattern

If z≠z′ and each of z,z′ both realizes the shifts {1,λ,μ}, then

    μ⁻¹ = 1+u(α−1),   u∈F.

Indeed the reciprocal shifts solve the two affine equations L(zv)=L(z′v)=1. Their left sides are linearly independent. Nondegeneracy follows because for every nonzero w the functional v↦L(wv) is nonzero; and z′ cannot be a scalar multiple of z since both are monic and different. The solution space is a line containing 1,α. The q exceptional reciprocal shifts form an affine line not passing through zero: its logarithms are a translated cubic Bose B₃ set, by dividing by α−1 and using 1/(α−1)∉F. Every shift outside this list appears in at most one copy of the three-site pattern. This bound passes to actual integer lifts when the three lag residues are fixed and the base sites are different, since pair sites inject modulo q³−1.

## Monic quadratic grid on the exceptional pencil

Take linear polynomials l,m representing λ=l(θ)/m(θ), unique up to scaling, with leading coefficients a,c respectively (a or c may be zero). As in BoseChowlaShiftSpectrum.md, the upper and lower ambient quadratics are P_v=P₀+v l and Q_v=Q₀+v m for v∈F, where

    mP₀−lQ₀=(c−a)g,   g=minpoly(θ).

Here λ is true exactly when a=c. For the shift with reciprocal 1+u(α−1), the corresponding polynomial at site v is

    K_(u,v)=(1−u)P_v+uQ_v.

For any selected columns U⊂F their common split rows are the v for which all K_(u,v), u∈U, split over F. When 0,1∈U these are exactly the S-upper sites realizing all of the corresponding shifts; the formulas also hold on the ambient line for other U. At a true ratio, P_v and Q_v share one linear factor for every v, so all q² entries split. Assume below that λ is off, equivalently a≠c. Every finite column is a base-point-free degree-two pencil: its constant and linear terms in v are K_(u,0) and l_u=(1−u)l+um. At u=0 this follows from the identity above and irreducibility of g. For u≠0 use l_u P₀−l K_(u,0)=u(c−a)g; a common root would contradict this identity since l,l_u are coprime and the root of a degree-one F-polynomial is in F. At infinity the monic K_(u,0) does not vanish. Similarly every F-rational row is a base-point-free degree-two pencil in u: P_v and Q_v have no common root, since a simultaneous root must be a conjugate of θ while P_v is a monic quadratic over F.

## Odd characteristic: a graph determines the leading constant for every list

For each u∈U make an edge joining the two projective geometric branch values of the discriminant D_u(v)=disc_X(K_(u,v)). There are two distinct ones since this base-point-free degree-two cover is separable. Its polynomial in v is quadratic with nonzero square leading coefficient, except possibly at the unique u with leading coefficient of l_u equal to zero: then it is linear and infinity is one branch value. The graph can be formed over F_(q²), which contains all quadratic roots.

Every geometric branch value is incident to at most two distinct columns. Indeed the discriminant at fixed finite v has degree at most two in u and does not vanish identically. For the latter point a nonconstant affine line of monic quadratics cannot consist entirely of squares in odd characteristic (the conic of squares in the projective plane contains no line). The row is nonconstant even at geometric v: the algebra element α−1 acts invertibly after scalar extension, and P₀+vl is a nonzero monic polynomial. At infinity the discriminant is the square of the X coefficient of l_u, vanishing for only one u. Different finite columns have geometrically distinct quadratic covers by the three-conjugate argument of BoseChowlaShiftSpectrum.md, applied to their coefficient pencils (their leading coefficients differ). Thus two edges cannot have the same two endpoints. In particular the selected graph consists of paths and cycles, allowing isolated branch points to be omitted.

For k=|U|≥1 and C(U) its number of cycle components,

    # common split rows = q / 2^(k−C(U)) + O_k(√q).

To prove this, expand the product of the k square indicators, with O(k) error in the total count at the roots. A product of the selected discriminants has even geometric divisor exactly when the corresponding edge set has even degrees, i.e. is a union of full cycles. None of these cycles contains the vertex at infinity because its degree is at most one. Each involved discriminant therefore has square leading coefficient, so their product is a square over F itself. These 2^C(U) contributions give q+O(k) each, including the empty product. All other products give O_k(√q) by the quadratic Weil bound after removing square factors. For example all but at most four further columns besides 0,1 have branch sets disjoint from those of both, and at each such column the three-shift multiplicity is q/8+O(√q).

## Even characteristic: the entire grid is either transverse or trace orthogonality

Write b(u,v) for the X coefficient of K_(u,v); it is bilinear-affine in u,v. The coefficient of uv is c−a≠0. In the full-rank case for this 2×2 coefficient matrix, the projective zero v(u) of b(u,·) is a Möbius function of u. The columns are separable and have distinct branch values (possibly infinity for one column). For any list of k different columns their common split count is q/2^k+O_k(√q). One proof uses the degree-2^k fiber product of quadratic covers with disjoint branch loci, as in SingerQuotientCorrelations.md. Equivalently, the column split indicators off the branch points are trace tests of rational functions with simple poles at distinct v(u); every nonempty sum has a simple pole, giving the Artin–Schreier Weil estimate.

In rank one, b(u,v)=(c−a)(u−u*)(v−v*) for unique finite u*,v*. Precisely this row and column consist of double-root quadratics. Write K_(u,v)=X²+b(u,v)X+d(u,v). At u≠u* let B_u=(c−a)(u−u*) and let d₁(u) be the v coefficient of d(u,v). Set

    γ_u = sqrt(d(u,v*))/B_u + d₁(u)/B_u²,    γ_(u*)=0,
    τ_v = 1/(v−v*) for v≠v*,                 τ_(v*)=0.

Then the entire q×q splitting matrix, including its all-double row and column, is exactly

    K_(u,v) splits  ⇔  Tr_(F/F₂)(γ_u τ_v)=0.

For ordinary entries apply the quadratic splitting test Tr(d/b²)=0 and invariance of the absolute trace under squaring. The variable τ is a permutation of F. So is u↦γ_u: in every regular F-rational row, the monic quadratic pencil has exactly one double member (u*) and its direction has degree one. The unique root of that direction cannot occur in any member by base-point-freeness; all remaining q−1 rational root parameters each determine a unique member. Thus if n members split, 2n−1=q−1 and n=q/2. This makes the Fourier transform of the multiset of γ_u vanish at every nonzero τ. At zero it is q, so Fourier inversion on the additive F₂-vector space shows each coefficient occurs once. The count for every list U is exactly

    q / 2^dimension_(F₂)(span{γ_u:u∈U}).

Rank one occurs precisely for the q(q−1) off shifts that are squares of nontrivial true ratios: there is an all-double row iff both P_v and Q_v are squares of linear factors, which produces exactly those shifts. Squaring is injective in the cyclic group of odd order q³−1. Such a shift cannot be true, since different upper and lower squares have disjoint parameter supports. Of these shifts, exactly 2(q−1) have the all-double column equal to 0 or 1, as classified in BoseChowlaShiftSpectrum.md; here R=q/2. In the remaining (q−2)(q−1) cases the two column labels are nonzero and different, hence R=q/4 exactly.

## Mean number of dense third shifts

Put R_u equal to the common count in columns 0,1,u. Every F-rational row among the R chosen by columns 0 and 1 has a base-point-free monic pencil in u. At infinity its member Q_v−P_v always splits after homogenization (it is linear or constant). Consequently its number of affine split entries is (q−1+r_v)/2 for a separable pencil, with r_v the number of rational ramification points: zero or two in odd characteristic, one in even characteristic. In characteristic two an all-double row instead contributes q. It is unique if present. Thus

    (q−1)R/2 ≤ Σ_u R_u ≤ (q+1)R/2                    (odd q),
    Σ_u R_u = q(R+e)/2,   e∈{0,1}                     (even q),

where e=1 precisely in the rank-one case. A positive proportion of the q pencil shifts have ≥R/4 realizations when R>0 and q is large; outside the pencil the number is at most one. The stronger list formulas specify the exact leading behavior inside the pencil.

These results describe fixed three- and higher-shift intersections in a finite critical construction. They do not supply a density conclusion for general infinite integer B₃ sets.
