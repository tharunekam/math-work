# Nielsen–Okamura Conjecture 9.1

## What is established

The registered statement, Git blob `e7ce661d79053557b2c5fc5dfc5137a9b8785100`, matches the authors’ full all-dimensional conjecture. The Euclidean metric identifies the cubic with a symmetric vector-valued bilinear product. Swapping its sign gives the dual connections. For smooth coefficients, existence, uniqueness and the inverse function theorem for the geodesic initial-value map identify the quantified small-velocity segments in the statement with the canonical geodesic branches on an open neighborhood of the diagonal. Smooth geodesics can be extended just beyond each endpoint, as required by the statement. Dimension zero is immediate.

The authors already prove that local midpoint complementarity gives a homogeneous vector quartic in the direction. At each point write K for the product and B_p for its derivative along p. For every h their necessary equation is

    E(h) = 2 K(h,B_h(h,h)) + 5 B_{K(h,h)}(h,h) − 4 B_h(h,K(h,h)) = 0.

The original paper proves constancy in one dimension and for arbitrary fixed cubic multiplied by a scalar function. Its shear construction violates total cubic symmetry. Remark 9.4 explicitly leaves sufficiency of this quartic condition open. JD Jones provides an independent dimension-two proof based on the quartic equation. The planar proof classifies exceptional binary cubics by two graphs over their trace vectors and checks derivative tangency separately on both. Targeted primary-source searches found no proof in all dimensions. [Nielsen–Okamura, §9](https://arxiv.org/html/2609.07551v2#S9) · [Jones, PlanarMidpoint](https://github.com/JD-Jones-ASES/PlanarMidpoint)

## Pointwise and dimensional obstacles

Take an orthonormal basis in dimension at least two. The nonzero jet C=e₁³, DC=e₂*⊗e₂³ satisfies E=0 at a point, since all mixed factors vanish. Thus polarization of E at one point cannot force DC=0 even for nonzero C. This jet is realized by the smooth field C(x)=e₁³+x₂e₂³ at the origin. This observation concerns one point only.

There are also higher-dimensional full-support exceptions that the planar trace graphs cannot describe. In dimension three take symmetric C₀₁₂=1 and all other coefficients zero. It has zero trace and spans all of V. One nonzero integer derivative in the kernel of E, listing independent symmetric components only, is

    B₀[000,011,022] = (−1,−1,−3)
    B₁[001,111,122] = ( 1, 1, 3)
    B₂[002,112]     = (−2, 2).

Substitution gives E(h)=0 identically. Exact rational linear algebra on 15 unisolvent quartic test directions in three variables gives nullity two. In this example the displayed jet changes the trace, so it does not provide a field counterexample. Restriction to arbitrary two-dimensional planes is unavailable because K(v,v) need not be tangent to those planes.

## A reduction to the support dimension

For a symmetric cubic at a point write W=span{K(p,q)} and U=W⊥. By cubic symmetry U is precisely the radical of K. First suppose W is *locally fixed*. Fix u in U, and denote T=B_u restricted to W. The coefficient of s in E(v+s u)=0, for v in W, yields K(v,T(v,v))=2T(v,K(v,v)). Pair with v to deduce ⟨K(v,v),T(v,v)⟩=0. Differentiate this polynomial identity in v and use symmetry. One obtains K(v,T(v,v))+T(v,K(v,v))=0. Thus both vector terms vanish.

In K(z+s x,T(z+s x,z+s x))=0 take the coefficient linear in s and pair with x. This gives ⟨K(x,x),T(z,z)⟩=−2⟨K(x,z),T(x,z)⟩. Applying the same argument after swapping K,T and polarizing yields K* T=T* K as operators on Sym²W. Since K maps Sym²W onto W, ker K lies in ker T. Hence T=M K for a self-adjoint operator M on W. Total symmetry of T implies M commutes with each multiplication K(v,·). Consequently products between distinct eigenspaces vanish, while each eigenspace is closed under multiplication. For v in a λ-eigenspace, ⟨K(v,v),T(v,v)⟩=λ‖K(v,v)‖²=0. If λ≠0, that whole eigenspace lies in the radical, a contradiction to the definition of W. Therefore T=0 for every transverse u. A field with fixed support W is locally independent of the transverse coordinates, and its restriction to W satisfies the lower-dimensional quartic equation.

## Differential control of moving support

Work in an open set where the dimension of W is constant. W varies smoothly there. Write N_p:W→U for the normal derivative of W along p, so that normal projection of B_p(v,z) is N_pK(v,z) for v,z in W. If u∈U, B_p(u,v) belongs to W and B_p(u,u')=0 for u,u'∈U. These follow by differentiating the tensor on a moving orthonormal frame, or differentiating its orthogonal support projector.

For h=v+s u, q=K(v,v), the normal coefficients of E at orders zero and one are

    5 N_q q = 4 N_v K(v,q),          N_u K(v,q) = 0.

The vectors K(v,K(v,v)) span W. In fact, a vector z in W orthogonal to all of them satisfies D_z ‖K(v,v)‖²=0 identically. On the line v+t z this squared norm is constant. Its coefficient of degree four forces K(z,z)=0, then the coefficient of degree two forces K(v,z)=0 for all v. This puts z in the radical, hence z=0. We conclude N_u=0 whenever u is radical. The radical distribution is therefore parallel along its local affine leaves.

For each fixed u∈U define the shape operator M:W→W by Mv=N_v* u. The order-zero normal identity becomes

    5⟨Mq,q⟩ = 4⟨Mv,K(v,q)⟩          for every v∈W.

If all these M are skew on the stratum, then they all vanish. To see this, extend u smoothly and constantly along each affine radical leaf, using a local transverse section. Its flow is Φ_t(x)=x+t u(x). On the normal quotient by U the operator Du induces −M. Differentiating u(Φ_t(x))=u(x) in x and passing to that quotient gives M(t)(I−tM(0))=M(0). The spaces W are fixed along this leaf, so M'(0)=M(0)² is both skew and symmetric. Thus M(0)=0, and W is locally constant.

## Consequences proved on paper for ranks one and two

For support rank one, choose a unit generator e. Then K(e,e)=c e, c≠0. Evaluating the normal identity at e gives 5c²N_e e=4c²N_e e and hence N_e=0. Combined with N_u=0 this makes the support locally constant. The fixed-support result recovers the one-dimensional conclusion.

For support rank two, choose v=e₁ to maximize the binary cubic on the unit circle, and normalize its positive maximum to one. In an orthonormal frame the coefficients are then (1,0,c,d). For v=(x,y), put q=(x²+c y²,2cxy+d y²). The five coefficients of 5⟨Mq,q⟩−4⟨Mv,K(v,q)⟩ are homogeneous linear equations for (M₁₁,M₁₂,M₂₁,M₂₂). In the order x⁴,x³y,x²y²,xy³,y⁴, their coefficient matrix is

    1                   0              0                     0
    0                   10c−4          −8c²+6c               0
    −8c²+6c             5d             −12cd+5d              12c²−4c
    −4cd                2c²−4c         6c²−4d²               8cd
    5c²                 cd             5cd                   −4c²+d².

Two 4×4 minors are −32cf and −4dg, where U=d²,

    f = 6c⁵+4c⁴−2c³ +(5c²−6c+3)U,
    g = 24c⁵+44c⁴−36c³ +(20c²−17c+5)U.

Their resultant in U is 98c³(c−1)³. When cd≠0, a nonzero M would give c=1 and 0=f=2(U+4), impossible over the reals. If c=0, the minor using rows one, two, four and five equals 16d⁴, so d=0 and the tensor has rank one. If d=0, that minor equals −64c⁵(c+1), leaving c=−1 as the only rank-two exception. For this exception q=(x²−y²,−2xy), so ‖q‖=‖v‖², the map v↦q is surjective on the unit circle, and K(v,q)=‖v‖²v. The shape identity implies the maximum absolute value of ⟨Mv,v⟩ over the unit circle is at most four fifths of itself. Hence M is skew. This holds also in the nonexceptional case M=0. The preceding affine-leaf argument now makes W locally fixed on the whole rank-two stratum.

Jones’s *differential* planar theorem applies on W to E=0. Together with independence of transverse coordinates this makes the field locally constant at rank-two points when its rank is everywhere ≤2. Any nonempty level set of such a rank-two value is both open and closed, by local constancy and continuity. Connectedness makes the field constant. If rank two never occurs, the same argument applies on the rank-one locus and the remaining all-zero case is immediate. Thus this is a dimension-independent paper reduction proving the conjecture for fields of support rank at most two, including moving support. The reduction is independent of any unproved generic injectivity at singular jets.

The all-rank target remains open in this review. The normal shape identity does not by itself establish its general-rank analogue, and a full-support cubic in dimension ≥3 has no radical to which this reduction applies. These calculations have not been formalized or run through a Lean checker.

## Two further all-dimensional reductions

For the normal shape equation, suppose the complexified restricted cubic on W has no nonzero critical point. In linear coordinates the components q_i of K(v,v) form a homogeneous regular sequence of quadrics. In the coordinate ring A = ℂ[v]/(q_i(v)−v_i), one has q=v and K(v,q)=v. Thus the shape equation places the homogeneous quadratic ⟨Mv,v⟩ in the ideal. No nonzero homogeneous quadratic lies there. Indeed, any expression of degree at most two in that ideal can be written with constant multipliers: cancellation in the highest terms gives a homogeneous relation among the q_i, generated by Koszul syzygies, which reduce the maximum multiplier degree upon replacing each q_i by q_i−v_i in the corresponding syzygies. Comparing the linear coefficient −Σ a_i v_i forces all constant multipliers zero. This gives skew M in arbitrary support dimension on that smooth-cubic locus. The Riccati argument then makes the support fixed locally, provided this condition holds on the neighborhood.

The same ring applied to the full quartic equation gives (2L_v+I)B_v(v,v)=0, where L_v(w)=K(v,w). When the matrix is invertible on the idempotent scheme, each coordinate of B_v(v,v) belongs to the ideal. The same degree reduction gives linear multipliers in this degree. Homogeneity at degrees one and two forces the constant parts zero and the linear parts to form a skew matrix. Consequently B_v(v,v) has coordinates of the form ⟨A_j v,q(v)⟩ with A_j skew. Resonant idempotents, cubics singular over ℂ, and elimination of these remaining rotations require more work.

An independent consequence of the planar certificates is rigidity of the explicitly presented all-dimensional axial family C=J(a)+σU(a), where J(a)_{ijk}=δ_{ij}a_k+δ_{ik}a_j+δ_{jk}a_i and U(a)=a⊗³/‖a‖². Take smooth a≠0 and σ varying freely. At a given point, every fixed plane P containing a is a subalgebra of K there. By cubic symmetry K(P,P⊥)⊂P⊥. Consequently the orthogonal projection of E(h) for h∈P is the planar obstruction of the projected jets. At that point these are the derivatives of the same family evaluated at the projected vector field a_P with derivative PDa, since the derivative of its denominator agrees there. In a frame with e₁=a/‖a‖, the binary cubic divided by ‖a‖ has coefficients (3+σ,0,1,0). This lies outside Jones's exceptional graphs except for σ=−3, where it is on R. The quartic kernel is zero on the open σ≠−3 locus. On the interior of σ=−3 the projected jet is tangent to R, where the tangent-kernel certificate applies. Both yield zero projected derivative. In the binary coefficients, component 011 detects the variation along the axis, 111 detects the perpendicular variation, and 000 then detects dσ, using zero-based indices. Thus PDa|P=0 for all P containing a, and dσ=0. These facts give Da skew and Da(a)=0. The Euclidean Killing equation, by commuting mixed derivatives, gives local constancy of Da; differentiating Da(a)=0 now gives (Da)²=0, so Da=0. Continuity patches the boundary of the exceptional set. In dimension ≥2 this includes arbitrary smooth combinations of the rotationally axial and rank-one components where the former's coefficient does not vanish. The pure rank-one case was handled separately above. This extends the constant-coefficient trace-axis case independently identified by the root reviewer.

## Generic rigidity and the commuting case in every dimension

The pointwise quartic jet map B↦E is injective at every full-support orthogonally diagonal cubic K_i(v,w)=λ_i v_i w_i, with all λ_i≠0. Set x_i=λ_i h_i and T_{p,jkl}=B_{p,jkl}/(λ_p λ_j λ_k λ_l). The output component of E for this K is λ_j times that for the unit diagonal cubic on T,x. Crucially the rescaling preserves symmetry in j,k,l. For the unit diagonal cubic the coefficient identities below exhaust all entries of B; p before the comma denotes the derivative direction. Every equation involves a single index set (the union of the output index with the monomial support).

* One distinct index. The coefficient of x_i⁴ in E_i is 3B_{i,iii}.
* Two distinct indices i,j. The coefficients of x_j⁴, x_i³x_j, x_i²x_j² in E_i are respectively B_{j,ijj}, 10B_{i,iij}−2B_{j,iii}, and −4B_{i,iij}+7B_{i,ijj}+5B_{j,iii}. Applying these in this order to both choices of output kills all six entries.
* Three distinct indices i,j,k. The coefficients of x_i²x_jx_k, x_j³x_k in E_i are 14B_{i,ijk} and 6B_{j,ijk}−4B_{k,ijj}. Applying all permutations kills the nine entries.
* Four distinct indices. Put b_p=B with derivative index p and the other three cubic indices. In E_i the coefficient of the product of all four variables is four times the sum of the three b_p with p≠i. All four of these sums vanish; hence each b_p is zero.

For each d, the matrix of B↦E has polynomial entries in C. Thus the rank-deficient values lie in a proper real algebraic set. A solution meeting its complement once is locally constant there and therefore globally constant: the preimage of that one regular value is closed and every point of that preimage has a regular neighborhood on which DC=0. Any nonconstant solution must lie entirely in the algebraic exceptional set.

If all multiplication operators K(v,·) commute, they admit a common orthonormal eigenframe at each point because they are self-adjoint. Symmetry K(v,w)=K(w,v) then forces K(e_i,e_j)=0 for i≠j, giving the diagonal presentation. Locally constant rank suffices even with a varying frame and zero coefficients. On the support W all diagonal coefficients are nonzero. The normal shape identity simplifies to q_i=λ_i x_i² and K(v,q)_i=λ_i² x_i³. The coefficients x_i⁴ give M_ii=0. The coefficients x_i³x_j with i≠j give M_ij=0. Hence all normal shapes vanish, W is locally fixed, and the preceding transverse lemma and diagonal jet calculation freeze K locally. The maximum-rank locus is open. A level set of a maximum-rank value is both open and closed, giving constancy on the connected domain. As an application, if both D+K and D−K are flat their sum of curvatures gives 2[K(v,·),K(w,·)]=0; this proves the dually flat subclass of the conjecture in arbitrary dimension.
