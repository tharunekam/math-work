# Four-term shift spectrum of cubic Bose–Chowla clouds in all characteristics

Let K/F be a degree-three extension of finite fields with |F|=q, let θ∈K∖F, and put X=θ+F. For λ∈K× consider

    R(λ) = |X·X ∩ λ(X·X)|.

This is the cyclic pair-sum overlap of the discrete logarithms of X. There are q(q+1)/2 sites at λ=1, zero at λ∈F×∖{1}, and exactly q at each true nontrivial ratio λ∈X/X. At every remaining shift the following classification applies.

* In odd characteristic, R(λ)=q/4+O(√q) uniformly in λ and θ.
* In characteristic two there are exactly 2(q−1) exceptional shifts. They are λ_v=v/(θ+Tr_(K/F)(θ)+v) for v∈F× and their inverses, all distinct. At each, R(λ)=q/2 exactly. Every upper pair at λ_v is a repeated parameter; at its inverse the lower pair is repeated.
* At every other nonscalar shift in characteristic two, R(λ)=q/4+O(√q) uniformly. In both characteristics every separable case below satisfies |4R(λ)−q|≤2√q+14.

In particular a 1/4 asymptotic ceiling on all off-difference cubic Bose templates fails in characteristic two. The finite shift value is understood modulo q³−1. The precise kernel-checked assertion on unrestricted infinite integer B₃ sequences remains open.

## Reduction to a line of monic quadratics

Identify an unordered pair with the monic split quadratic P for which its site is P(θ), writing its roots with the appropriate minus signs. Different quadratics of degree below three have different evaluations. Similarly, products of three sites determine their parameter multiset because equality of monic cubics at θ makes their degree-at-most-two difference zero. At a true ratio (θ+i)/(θ+j), cancellation in this cubic equality gives exactly the q pairs with common third parameter. A scalar λ≠1 cannot relate two monic quadratics, by comparing leading coefficients and evaluating at the cubic element.

Every nonscalar λ has a representation

    λ = l(θ)/m(θ),    l=aX+b,   m=cX+d,    ad−bc≠0,

unique up to common scaling. Indeed the two planes W=span_F{1,θ} and λW intersect in a line. If they agreed, multiplication by λ would preserve a two-dimensional F-space, whereas every non-scalar in K has degree three. An element of their intersection gives the representation, and two representations agree as rational functions since their cross product has degree at most two and vanishes at θ. The condition a=c is exactly a true nontrivial ratio.

Let g be the monic cubic minimum polynomial of θ. For a≠c the monic quadratics P,Q giving a potential pair record satisfy

    mP−lQ=(c−a)g.

All solutions are P=P₀+t l and Q=Q₀+t m, t∈F. To see existence take the intersection of the affine planes θ²+W and λ(θ²+W). Their directions meet in a line and span K, so the affine planes always meet in a line. The polynomial identity follows by leading coefficients. The coprimalities gcd(P₀,l)=gcd(Q₀,m)=1 follow by evaluating the identity at any root of a nonconstant linear denominator; g is irreducible and gcd(l,m)=1.

The two parameter maps φ(x)=−P₀(x)/l(x), ψ(x)=−Q₀(x)/m(x) are degree-two maps of projective lines. At a finite t, P_t and Q_t split over F exactly when each has a rational point in its fiber (the other root is then also rational, counting multiplicity). A notable feature is φ(θᵢ)=ψ(θᵢ) at the three distinct conjugates θᵢ of θ.

## Why two separable covers are independent

Assume φ and ψ are both separable. Their fiber product φ(x)=ψ(y) is geometrically integral. Indeed a reducible generic product of two separable quadratic extensions of an algebraically closed constant field's rational function field would force the quadratic extensions to coincide. Equivalently, solving φ(x)=ψ(y) gives a fractional linear map T with ψ=φ∘T (choose the orientation by inverting the map if necessary). The map is fractional linear because both degree-two rational maps have degree two and composition degrees multiply. There are exactly two such isomorphisms, exchanged by the deck involution J of φ. Frobenius permutes these two maps, so T is defined over F_(q²); J, being unique, is defined over F.

The values φ(θᵢ)=ψ(θᵢ) now imply T(θᵢ)∈{θᵢ,J(θᵢ)} for every i. The q²-power Frobenius permutes the three θᵢ transitively, and it commutes with T and J. Choosing either alternative at one root gives the same alternative at all three. Two projective linear automorphisms agreeing at three distinct points coincide. Thus T is the identity or J, forcing ψ=φ. This contradicts mP₀−lQ₀=(c−a)g≠0. This proves geometric irreducibility; separability of the generic product also gives geometric reducedness. The finite maps have no vertical or horizontal components in their fiber product.

The projective fiber product is a geometrically integral curve C of bidegree (2,2). By adjunction on the product of projective lines its arithmetic genus is one. Its normalization has genus at most one, with total singularity defect at most one. Thus the point counts of C and its normalization differ by at most one: a singularity of defect one has at most two geometric branches and there can be at most one geometric singularity. Hasse–Weil gives |#C(F)−q−1|≤2√q+1. See [Edixhoven's algebraic geometry notes, Theorem 14.1.1](https://gkorpal.github.io/files/EdixhovenAGnotes.pdf#page=105).

Write n_φ(t), n_ψ(t) for the number of rational preimages of t. Counting all projective t gives #C(F)=Σ n_φ(t)n_ψ(t). Away from branch values a nonempty finite split fiber gives four ordered point pairs. Each separable degree-two map has at most two geometric branch values by Riemann–Hurwitz, including in characteristic two. At the resulting at most four exceptional finite t, the difference between four times the split indicator and the number of point pairs is at most three. At infinity there are at most four point pairs. Consequently |4R(λ)−#C(F)|≤12, giving the asserted uniform estimate.

## The inseparable pencils in characteristic two

All maps above are separable in odd characteristic. In characteristic two, φ is inseparable exactly when l is constant and the coefficient of X in P₀ is zero. Indeed a rational function with a simple pole cannot be a square, while for constant denominator a monic quadratic has zero derivative exactly in the stated case. Write g=X³+g₂X²+g₁X+g₀, so g₂=Tr(θ) in characteristic two. With l=b, m=cX+d, the coefficient of X² in mP₀−lQ₀=cg gives c(P₀)_1+d−b=cg₂. Thus (P₀)_1=0 exactly for d=b+cg₂, and the corresponding ratio is λ_v above with v=b/c. The inverse condition treats ψ. Both maps cannot be inseparable because both linear denominators would have to be constant, violating ad−bc≠0. Uniqueness of the linear-fractional representation gives distinct λ_v, disjoint from their inverses, scalars, and true ratios.

For such λ_v every P_t is a square of a linear polynomial over the perfect field F. For the other pencil the denominator m has degree one. Of q+1 rational source points for ψ, the root of m and infinity map to infinity. Among the remaining q−1 source points, exactly one belongs to a repeated-root quadratic, since the X coefficient of Q_t vanishes for exactly one t and every field element has a unique square root. Others occur in pairs in equal finite fibers. The number of split finite quadratics Q_t is 1+(q−2)/2=q/2. This proves exact attainment and the assertion on repeated parameters.

## Odd-characteristic discriminant formula and integer lifts

For odd q, writing D(t)=disc(P₀+t l), E(t)=disc(Q₀+t m) gives the exact formula R(λ)=Σ_t 1_(D(t) square or zero)1_(E(t) square or zero). Both polynomials have degree one or two and are squarefree by the coprimality above. The product is not a scalar times a square, by the independence of the two separable covers. Weil's elementary multiplicative-character estimate therefore gives the alternative bounds (q−2−3√q)/4≤R≤(q+8+3√q)/4. See [Weil's character-sum bound, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14).

An integer lift whose distinct parameters reduce to corresponding logarithms modulo q³−1 inherits each cyclic *upper* bound for the reduced shift. At a true modular difference, any record forces a common vertex by the triple cancellation, giving a true ordinary difference as well. A zero modular shift forces coincident pair multisets, hence a zero ordinary shift. The q/2 exceptional equality itself counts cyclic records and need not persist for an arbitrary choice of integer representatives.

The odd-field validator [verify_bose_shift_spectrum.py](verify_bose_shift_spectrum.py) checks all 8,930 multiplicative shifts through p=17, including the exact discriminant count. The binary-field validator [verify_bose_even_shift_exceptions.js](verify_bose_even_shift_exceptions.js) checks all 37,443 shifts for q=2,4,8,16,32, including all 114 exceptional shifts and the repeated-summand directions.
