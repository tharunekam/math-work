# Rank with two noncommuting degree-two projections

For any quadratic weight v over Q, the twist E'_D, D=v(1-v), cannot have rational function-field rank three if it has two independent rational degree-two section maps, even when all other alleged generators have arbitrarily high degree. If there are six simple branch points the rank is exactly two. The prior bound r≤3−j handles a double fiber (j≥1). Together with commuting-conic.md, this leaves only rank-three candidates whose pivot is the sole independent degree-two direction. Rank-two constructions may still produce cube grids.

Here is the case of two noncommuting projections with six simple branch points. The maps from H, the smooth cover w³=D of the parameter line, are to E₀ given by y²=x³+16. The ordinate of any degree-two section b satisfies that b(1-b)/D is a cube. Consequently each of the six branch points belongs to the three fibers of b over 0,1,∞. Since the degree is two all six preimages are simple. The associated covering involutions commute with the cubic deck group and descend to rational involutions of the parameter line, acting without fixed points on the six-element set. The descent loses no rational automorphism: a deck rotation other than the identity is not defined over Q. Two distinct independent maps give distinct involutions. Otherwise both factor through the same quotient of degree two with elliptic target, whose maps to E₀ have rational homomorphism rank one since End_Q(E₀)=Z.

The two associated pairings share no edge. If they shared one, the permutations on the remaining four points would be double transpositions, which commute, so the original involutions would commute on six points and hence on the line. Their union is therefore an alternating six-cycle. Its two-step rotation R, the product of the involutions, has order three and two orbits of length three. The same is true on H since the action on the parameter line has rationally trivial kernel. The involutions generate S₃. Every branch point is rational because its Galois orbit lies in each of its two distinct rational pairs.

## Residual genus-two factor

Normalize one rotation orbit to {0,1,∞} by a Q-fractional-linear change. Up to reversal R acts there by s↦1/(1−s). Its fixed points e,e' are the conjugate roots of s²−s+1 in K=Q(ω). The coordinate z=(s−e)/(s−e') takes infinity to one and conjugation on rational s takes z to 1/z. Choose the generator orientation so R acts by z↦ωz. The first orbit is then z³=1, and the second orbit is z³=l where l=z(a)³≠0,1 and a is a rational representative. Thus l has norm one in K.

Over an algebraic closure H has a model
$$
                 y^3=(z^3-1)(z^3-l).
$$
The six branch exponents all equal one modulo three: D has simple zeros above 0,1 and double poles above ∞. The ratio of the displayed polynomial to the transformed D has divisor divisible by three, so it is a cube over the algebraically closed rational function field. Its cube root gives a deck-equivariant isomorphism. The rational lift of R acts by (z,y)↦(ωz,ω^d y) for d=0,1,2. It fixes the three points over z=0 exactly for d=0. It fixes the three over z=∞ exactly for d=2, as one sees from the regular ordinate y/z². The two fixed base points are conjugate over Q, and their fixed-point counts for the rational R agree. Hence d=1. This argument remains valid when the displayed change to y is defined only over the algebraic closure: counts of geometric fixed points are intrinsic.

The rational quotient C=H/⟨R⟩ has genus two. Geometrically it is described by U=y/z and X=z³, with
$$
  U^3=X-(1+l)+l/X,\qquad
  (2X-1-l-U^3)^2=(1+l+U^3)^2-4l .
$$
These two invariants generate the quotient field because adjoining z recovers H and has degree three. The sextic on the right is separable for l≠0,1. After rescaling it has the form Y²=x⁶+c x³+1, where c²=4(1+l)²/(1−l)².

The quotient by the full S₃ has genus zero. All three reflections are conjugate and each fixes six points of H since its degree-two quotient is elliptic. The two rotations have no fixed points. The group-action Riemann–Hurwitz formula for genus four therefore gives 6=6(2g−2)+18, as required. In particular a reflection acts by -1 on the differentials pulled back from C, since its invariant part would descend to the full quotient. The elliptic differentials of the first two maps are invariant under their respective reflections. Their ⟨R⟩-averages vanish, since the averaging commutes with each reflection and there is no simultaneous invariant. Their pullbacks are independent: equivalently their two maps to E₀ induce a surjection to E₀², by independence and End_Q(E₀)=Z. Thus their two-dimensional span complements the two pulled back differentials from C. This gives a Q-isogeny J(H)∼E₀² × J(C). A third rational section would therefore force J(C) to have an E₀-isogenous factor.

## Integrality leaves a single hexagon

By the reciprocal quotient calculation in commuting-conic.md, the two elliptic factors of J(C) over an algebraic closure are isogenous and their j-product is 6912²(25−4c²)³/(4−c²)⁴. Here substitution gives the value
$$
            \frac{729(l-1)^2(9l-1)^3(l-9)^3}{l^4}.
$$
It must be an algebraic integer if either factor is isogenous to E₀. At every prime ideal not lying above 3 at which l has strictly positive valuation, the numerator is a unit and this is impossible. The expression is invariant under l↦1/l, so negative valuations away from 3 are also impossible. The unique prime of K above 3 has valuation zero on l because l times its conjugate equals one. It follows that l is a unit, and so is z(a) because z(a)³=l. The units of the Eisenstein integers are the six roots of unity. Since l≠1, necessarily l=−1.

The branch set now consists of the six roots of unity in z-coordinates, hence is a regular hexagon over the algebraic closure. Its six vertices are rational in the original parameter. It is Q-projectively equivalent to S={0,∞,±1,±3}: the map s↦3(s−1)/(s+3) gives a six-cycle on S, whose suitably diagonalized action is a rotation of order six. Any projective equivalence matching the cyclic hexagons is defined over Q since it takes three rational vertices to rational vertices. Their stabilizer is the dihedral group D₆: in real coordinates every stabilizer acts on the six real vertices by preserving or reversing their cyclic order, and rotations and reflections realize these actions. The free involutions on the vertices are the three opposite-edge reflections and the central half-turn. The half-turn commutes with every stabilizer, so both of our noncommuting involutions are edge reflections. A rotation conjugates any edge reflection to the representative s↦3/s. It has pairs {0,∞}, {1,3}, {−1,−3}. Giving these pairs the pole, zero and one labels in an appropriate order normalizes A+B=C by the quadratic identity (s+1)(s+3)−(s−1)(s−3)=8s. The corresponding ABC equals −8f(s), f=s(s²−1)(s²−9); the cube class is [f]. All six orders of the labels preserve this cube class. As D=AB/C², its cube cover is deck-equivariantly isomorphic over Q to w³=f.

## A twisted good-reduction test closes the hexagon

For every section (X,Y) on Y²=X³+16D², pass to H₂ with h³=2D and map to
$$
                (X/h^2,Y/h^3)\quad\hbox{on}\quad E_4:y^2=x^3+4.
$$
Constants allowed by the deck action are finite. Rationally independent sections induce independent homomorphisms on J(H₂), since the change over the algebraic closure to the original H and E₀ multiplies coordinates by fixed constants and preserves group relations. Three independent maps would give a surjection J(H₂)→E₄³ over Q and a one-dimensional complementary abelian variety up to Q-isogeny.

The smooth projective H₂ has model h³=2f(s) and has good reduction at 7. The six branch points stay disjoint and ramification is tame. Its F₇-points are exactly the five finite branch points and infinity: at s=±2 the right-hand sides are 3 and 4 mod 7, neither a cube. Thus its Frobenius trace is 2. The trace of E₄ is 5 at 7 by direct enumeration (the only F₇-points are (0,±2) and the origin). The remaining elliptic factor would have Frobenius trace 2−3·5=−13, exceeding the Hasse bound 2√7 in absolute value. Equivalently the remaining two Frobenius roots of the good genus-four reduction each have absolute value √7. This disproves rank three. Twisting before counting keeps track of the deck orientation, which an ordinary point count on H can lose.

The two degree-two maps form a saturated integral basis modulo torsion. In their rational span the degree form is 2a²+2b²+2Bab for some |B|<2 by positive definiteness. Rounding both coordinates of a nonzero lattice coset to absolute values at most one half would give positive integral degree at most 1+|B|/2<2. The genus-four curve has no degree-one elliptic quotient. This also gives a saturation argument independent of commutativity.

No test here bounds generator degrees, coefficient heights, or numerical specialization ranks. The rank-two cases and the quadratic covers with only one independent degree-two direction remain possible sources of a full cube square.
