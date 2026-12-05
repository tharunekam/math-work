# Elliptic periods in the odd-field Bose shift tables

This refines the cycle correction in BoseHigherShiftPencils.md. Let g(X)=X³+g₂X²+g₁X+g₀ be the minimal polynomial of the cubic parameter θ over F_q.

## Just q canonical tables contain every nontrue shift

For each t∈F put β=θ²+tθ and k=g₂−t. Every nontrue, nonscalar ratio has a unique representation

    λ=(β+u)/(β+u′),   u≠u′∈F,

with unique t and ordered u,u′. Indeed λ/(λ−1) is determined, and the direction of its nonconstant part modulo F is [β] in ℙ(E/F). The omitted direction [θ] gives precisely the nontrivial true ratios, as follows by rewriting λ/(λ−1)=(θ+i)/(i−j). Once t is fixed the coefficient and constant of λ/(λ−1)=(β+u)/(u−u′) recover u,u′. Every nonscalar gives an element outside F in this transformation. The remaining q directions each yield q(q−1) ordered pairs.

For fixed t use the full column and row table

    K_(u,v)(X)=X²+tX+u + v[(u+t k−g₁)X+k u−g₀].

This represents (β+u)y at θ with y=1+v(θ+k). These are exactly the common monic-plane entries for distinct columns u,u′: the conditions are L(y)=0, L(βy)=1, and the displayed y parametrizes their affine line. The identity

    K_(u,v)(X)=(X²+tX+u)(1+v(X+k))−v g(X)

gives the coefficients. For a triple of distinct columns the ordered pair of lags is λ=(β+u)/(β+u′), μ=(β+u)/(β+u″). Different ordered column tuples give different ordered lag tuples; the first lag already determines t,u,u′.

In characteristic two the rank-one trace table is precisely t=0, because the X coefficient t+v(u+t k−g₁) has coefficient matrix determinant t. In its trace formula put W=1/sqrt(u+g₁) when u≠g₁, and W=0 at g₁. The column coefficient becomes

    γ = W + (sqrt(g₁)+g₂)W² + (g₂g₁+g₀)W⁴.

In particular this explicit linearized polynomial is a permutation of F by the trace-label bijection in BoseHigherShiftPencils.md. All other t give the disjoint-branch case.

## The elliptic curve and its two rational ramification points

Suppose q is odd. For an arbitrary off-shift table denote the two base columns P_v,Q_v, write Q_v−P_v=e(v)X+d(v), and write P_v=X²+p₁(v)X+p₀(v). The incidence curve disc_X((1−u)P_v+uQ_v)=0 has discriminant as a polynomial in u equal to

    16 R(v),  R(v)=d²−p₁ e d+p₀ e²=Res_X(P_v,Q_v−P_v).

This is a cubic with three different Frobenius-conjugate roots: a common root of P_v and Q_v must be a conjugate θ_i of θ, and the three corresponding v-values are −P₀(θ_i)/l(θ_i), conjugates of an element of degree three (the monic quadratic P₀ cannot be proportional to the linear l). The polynomial has degree at most three by its expression and cannot vanish identically since its pencils at F-rational v are coprime. Hence the incidence curve has the smooth elliptic normalization E:y²=R(v). The (2,2) curve has arithmetic genus one, so it is already geometrically smooth. In this model the projection to v has unique rational ramification point O_v at infinity. The other three branches are nonrational. In particular E(F) has odd order with origin O_v, since the nonidentity two-torsion points lie over those three roots.

The branch above u=∞ is a unique rational point O_u distinct from O_v. In canonical coordinates it is B=(0,1): take P=K_(0,v), Q=K_(1,v), so e=v, d=1+kv. At v=0 the point on the finite-u sheet has y=−1 and the other point has y=1, since the quadratic formula gives 4y=2e²u+2p₁e−4d. Equivalently at u=∞ the discriminant of the direction 1+v(X+k) is v², so the only point there has v=0. Substitution at the root of that direction yields the particularly short expression

    R_t(v)=−v³g(−k−1/v) = 1+c₁v+c₂v²+c₃v³,
    c₁=2k−t,     c₂=k²−2tk+g₁,     c₃=−t k²+g₁k−g₀.

For finite t∈F the leading term is nonzero, since g(−k)≠0. Both covers have unique rational ramification points: for the u-projection finite branch values would require l_u and K_(u,0) to share a root, excluded for every u∈F, or equivalently use the analogous cubic resultant in u.

With origin O_v, the involution swapping sheets of the v-projection is P↦−P, while that of the u-projection is P↦2B−P. Indeed the sum of a pair in a degree-two fiber is constant in the elliptic group, equal to twice any ramification point. Their composition is translation by 2B. Write N=|E(F)| and ℓ=ord(B). Then ℓ is odd and ≥3.

Every graph cycle in the full finite-column graph has length exactly ℓ, and the number of such cycles is (N/ℓ−1)/2. For clarity the graph edges are columns between their two geometric branch values. A nonrational conjugate pair is an isolated edge: any other rational column touching one would touch both, contradicting the distinct-cover property. Rational incidence flags are precisely E(F). Each pair of nonzero opposite cosets in E(F)/⟨B⟩ gives a cycle: alternately exchanging the u and v sheets traverses an orbit of translation by 2B, returning after ℓ steps. The two cosets supply the two flag orientations around this cycle. The quotient has odd order, so the only coset equal to its negative is ⟨B⟩. Its component has the fixed flags O_u,O_v at the two ends and yields a path, with u=∞ omitted. This proves the count. In particular every minimal dependence of quadratic splitting tests in a given table has the same odd cardinality.

## Exactly which third-shift configurations gain a factor two

For three distinct chosen columns, the intersection has q/8+O(√q) split rows except when those columns form an entire triangle, in which case it has q/4+O(√q). A type can contain a triangle only at ℓ=3. On the cubic model this is exactly the flex condition at B=(0,1). The tangent line is y=1+(c₁/2)v, and comparison of its square with R_t gives

    c₁²−4c₂ = −3t²+4g₂t−4g₁ = 0.

There are at most two such t in all odd characteristics. In characteristic three the displayed polynomial cannot be identically zero, since g₂=g₁=0 would make the cubic inseparable. Conversely the flex does give ℓ=3; when N=3 the number of triangles is zero. Each triangle has six orderings. Therefore among all off shifts and additional distinct shifts on their reciprocal pencils the exact number of ordered enhanced configurations is

    Σ_(t: −3t²+4g₂t−4g₁=0) (|E_t(F)|−3).

It is O(q), among q²(q−1)(q−2) eligible ordered triples of columns. Every additional shift outside the corresponding reciprocal pencil has at most one common upper site.

## Uniform sparsity of every fixed-order dependence

For fixed odd n, the types with nB=O number at most n²−1, uniformly in the odd characteristic. The generic section B over the rational-function field has no odd torsion. To see this, write x=−k−1/v and Y=y/v²; the curve is the quartic Y²=(x+k)g(x). The old origin is the variable branch x=−k and the marked point is one of the two infinity points above x=∞. Over algebraically closed constants, transform the three fixed branch roots of g to 0,1,∞ by a constant fractional linear map. Their remaining variable branch becomes λ with λ a degree-one parameter; the two marked x-coordinates become λ and a fixed x₀ outside {0,1,∞}. After an allowed quadratic twist the usual Legendre coordinates give the variable ramification point T=(λ,0) and the infinity-point section P′ over x₀. Over an algebraic extension, the marked group element with the original origin corresponds to P′−T with the ordinary Legendre origin.

At λ→0 choose the complete Laurent series field with algebraically closed residue field. The coordinate y of P′ is a square root of x₀(x₀−1)(x₀−λ), a unit with a nonzero square root in this field because the characteristic is odd. On the integral Legendre equation P′ has nonsingular reduction while T reduces to the node (0,0). Points having nonsingular reduction form a subgroup, so nP′ cannot equal T. But n(P′−T)=0 for odd n would give exactly that equality, since T has order two. This excludes odd torsion, also when the characteristic divides n.

To bound the exceptional type count, scale to the monic model x=c₃v, y′=c₃y. Its Weierstrass coefficients a₂=c₂, a₄=c₁c₃, a₆=c₃² have degrees in t at most 2,4,6 respectively, and x(B)=0. The odd n-division polynomial is weighted homogeneous of weight n²−1 with a_i of weight i and x of weight two. Evaluating it at x=0 therefore gives a polynomial in t of degree at most n²−1. It is nonzero by the preceding generic argument and the division-polynomial torsion criterion. Thus for fixed k only O_k(1) of all q types have any graph cycle of length ≤k. For one such type and a fixed possible length n≥3 there are O(q) full cycles, each of which can be extended to an ordered k-column selection in O_k(q^(k−n)) ways. Altogether at most O_k(q^(k−2)) among the order-q^(k+1) distinct ordered k-column selections have an enhanced leading coefficient. Their actual correction remains the cycle count of the selected graph.

The companion checker computes R and the order of B by direct finite-field elliptic addition and compares with every component of every off-shift table graph over seven odd primes. These conclusions concern the finite affine cubic model; the unrestricted Erdős 41 root is open.
