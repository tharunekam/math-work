# The cubic-size projective Singer B₃ cloud and its pair-shift regimes

Let K/F have finite field degree four, |F|=q, and θ have degree four. In the cyclic group G=K×/F× of order q³+q²+q+1, take the projective line

    A={ [uθ+v] : [u:v]∈P¹(F) }.

This is a B₃ set with n=q+1. A homogeneous monic normalization is unnecessary: two projective products of three linear forms can agree at θ only when the homogeneous cubics are proportional, because their dehomogenized difference has degree at most three. Unique factorization recovers the three projective factors with multiplicities.

Put S=A·A and R(λ)=|S∩λS|. The identity has R=n(n+1)/2, and each nonidentity true ratio in A/A has R=n by triple cancellation. At every off-ratio shift exactly the following geometric regimes are possible.

1. Two independent separable quadratic pencils give |4R−(q+1)|≤2√q+13.
2. If the separable pencils become equivalent over an algebraic closure, they are a nonsplit quadratic twist over F and R≤2.
3. In characteristic two exactly 2q shifts are inseparable. Each has R=(q+2)/2, with all upper pairs doubled in one orientation and all lower pairs doubled at the inverse shift. There are no inseparable shifts in odd characteristic.

The uniform off-ratio upper bound in odd characteristic is q/4+O(√q). In characteristic two only the explicitly counted inseparable shifts can exceed this asymptotic ceiling. Ordinary integer lifts inherit the cyclic upper bounds through the distinct logarithms, as in [BoseChowlaShiftSpectrum.md](BoseChowlaShiftSpectrum.md). These are finite projective templates.

## Two homogeneous quadratic pencils

Let U=span_F{1,θ,θ²}. Multiplication by a nonscalar cannot stabilize U: its extension degree over F would divide both 3=dim U and 4=[K:F]. Thus U and λU are distinct hyperplanes whose intersection has dimension two. Choose two independent pairs of homogeneous quadratics (P_i,Q_i), i=0,1, with P_i(θ,1)=λQ_i(θ,1) for a representative of λ. Their projective linear combinations parametrize all candidate records. A candidate succeeds exactly when both binary quadratics split over F, counting repeated linear factors and factors at infinity.

The homogeneous form H=P₀Q₁−P₁Q₀ is either zero or a scalar multiple of the degree-four homogeneous minimum polynomial of θ. If H vanishes identically, unique factorization writes P_i=C A_i, Q_i=D A_i for two coprime independent A_i, up to a common choice of scalar. The same-degree factors C,D either are constant, making λ scalar, or have degree one, making λ a true ratio. Conversely a true nontrivial ratio has precisely the pencils obtained by multiplying its numerator and denominator by an arbitrary linear form. At an off-ratio shift H is nonzero and neither pencil has a base point: any common homogeneous divisor of two independent quadratic forms would be a rational linear factor and would divide the irreducible H.

Each pencil therefore defines a degree-two map φ or ψ between projective lines by sending a point to the unique pencil member vanishing there. After using the same projective parameter, φ(θᵢ)=ψ(θᵢ) at each of the four conjugates. The maps are distinct because H≠0. The record count is the number of rational parameters at which both fibers split.

## Separable maps and the nonsplit alternative

If the two separable quadratic extensions of the function field over algebraically closed constants are distinct, they are linearly disjoint. Their projective fiber product C is geometrically integral of bidegree (2,2). Its arithmetic genus is one, and its normalization differs in finite-field point count by at most one. Hasse–Weil gives |#C(F)−q−1|≤2√q+1. For every rational parameter outside the two maps' at most four geometric branch values, a doubly split fiber contributes four rational point pairs, while all others contribute zero. At a branch value the discrepancy from the four-times indicator is at most three. Thus |4R−(q+1)|≤2√q+13. The source for the point estimate and the normalization details appear in [BoseChowlaShiftSpectrum.md](BoseChowlaShiftSpectrum.md).

If the extensions coincide over algebraically closed constants, a projective linear map T satisfies ψ=φ∘T. The two choices are T and J∘T for the deck involution J of φ. If T were defined over F, then T(θᵢ) would be either θᵢ or J(θᵢ) at every conjugate. Frobenius is transitive on these four points and commutes with T and J. Either equality at one point would imply the same equality at all four, forcing T to be the identity or J; both would give ψ=φ. Hence no choice of T is rational, and Frobenius interchanges T and J∘T. At a rational unbranched doubly split fiber take a rational y for ψ. Then both points of the φ-fiber would be rational, including T(y). Frobenius would fix T(y) while also sending it to J(T(y)), which is distinct at an unbranched point. This rules out all such parameters. Only the at most two branch values of φ can contribute.

In odd characteristic the alternative is visible directly in the two homogeneous discriminants. Each is a squarefree quadratic in the pencil parameter. They are proportional exactly in the geometrically equivalent case, and the scalar factor in that case must be a nonsquare; otherwise the covers would already be equivalent over F.

## Counting the characteristic-two shifts

In characteristic two a coprime quadratic pencil defines an inseparable map exactly when the underlying projective line consists of all squares of binary linear forms. Indeed derivative zero makes the degree-two rational function a ratio of squares of linear forms, and uniqueness of reduced numerator and denominator gives a basis of the pure-square line. In U this is the subspace L=span_F{1,θ²}, since F is perfect.

An upper inseparable pencil requires λ⁻¹L⊆U. Its candidate inverses are exactly the projective points in U∩θ⁻²U. The two hyperplanes are distinct because θ² still has degree four, so there are q+1 such projective points. One is the identity; the remaining q give genuine lines of intersection equal to L. They cannot be true ratios, whose upper pencils have a fixed linear factor. No shift is exceptional in both orientations: a nonscalar stabilizing L would have degree two over F, and L would then be the quadratic subfield since it contains 1, contradicting θ²∉F_(q²). Taking inverses therefore gives exactly 2q off-ratio exceptions.

Every square quadratic in the inseparable pencil splits over F. The other pencil is separable and in characteristic two its degree-two map has exactly one geometric branch value: its nontrivial deck involution on P¹ has exactly one fixed point in characteristic two. This unique ramification point is rational. Among the q+1 rational source points one is in the ramified fiber, and all the others in split fibers occur in pairs. The number of split parameters is therefore 1+q/2 as asserted.

[verify_projective_bose_shift_spectrum.js](verify_projective_bose_shift_spectrum.js) compares all 9,494 shifts over q=2,3,4,5,7,8,11,13,16. In particular it finds actual nonsplit twist shifts for each of the odd fields, verifies their counts are at most two, and checks all sixty even-characteristic inseparable shifts.
