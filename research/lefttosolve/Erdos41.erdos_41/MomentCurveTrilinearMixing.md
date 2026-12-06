# Trilinear mixing on the cubic moment curve

Let γ(a)=(a,a²,a³) over F_q of characteristic greater than three. Fix an outsider w and translate parameters to write w=(0,2U,−3V), with (U,V)≠(0,0). In a five-distinct-site equation w+γ(d)+γ(e)=γ(a)+γ(b)+γ(c), the positive sites obey

    abc+U(a+b+c)+V=0.

The [pair-incidence formula](MomentCurveQuarterDeletion.md) says that, apart from O(q) ordered pairs, a,b determine c and support a simple witness exactly when the quadratic character of

    F(a,b)=[(a+b)(ab+2U)+V]²−4(ab+U)³

is one. We prove a uniform trilinear refinement. All constants are absolute, including across varying characteristics and outsiders.

**Theorem.** For any three bounded site weights f,g,h of modulus at most one, the weighted number of simple witnesses with ordered positive sites and unordered negative sites differs from half the weighted number of solutions of the displayed cubic relation by O(q^{15/8}). In the latter count discard denominator-degenerate pairs ab+U=0. Including all triples costs O(q) as well: only O(1) pairs have ab+U=U(a+b)+V=0, each allowing q choices. Restricting any one of the three positions to a bounded number of exceptional parameters costs O(q) solutions, including possible reducible fibres.

## An algebraic group for the positive sites

If U=0 the relation abc=−V is multiplication in G_m. Suppose U≠0, and let r,s be the two roots of Uz²+Vz−U². For distinct r,s use φ(a)=(a−r)/(a−s). Then φ(a)φ(b)φ(c)=r/s, as expansion using rs=−U and r+s=−V/U shows. With conjugate roots the rational parameter lies in the norm-one torus: φ(a)^q=φ(a)^{-1}. If the roots coincide at r, one has U=−r²,V=2r³ and the relation becomes 1/(a−r)+1/(b−r)+1/(c−r)=−1/r, by expansion around r. Thus the parameter curve, after deleting O(1) points, is the rational-point group H of a split torus, nonsplit torus, or additive line. These have q−1, q+1 and q elements respectively. An excluded constant positive position contributes O(q) pairs. We write the group operation multiplicatively, including in the additive case, and absorb the fixed target and inversion into h.

## Orbits of the discriminant divisor

Over the algebraic closure use the above rational group chart in both variables; its compactification is a projective line and translations are fractional-linear. The pair polynomial has degree at most four in each variable. All but at most seven original parameter rows have four distinct roots in the second projective line. At each fixed finite column b₀, F(a,b₀) is a nonzero polynomial in a, as shown in the pair note; at b₀=∞ its leading coefficient as a quartic in b is a². Thus there are no full coordinate lines in the projective zero divisor defined by bihomogenizing to bidegree (4,4). Symmetry gives the corresponding assertion for rows.

No irreducible component of this divisor inside the group square is an orbit of (x,y)↦(tx,t⁻¹y). Such an orbit fixes the third positive coordinate c=c₀. For finite c₀ and general a on the orbit, ab+U and ac₀+U are nonzero. Indeed a product orbit has nonconstant a,b, and the sole orbit where ab+U vanishes identically has c₀=∞; if U=0 the torus contains only nonzero parameters. Applying the discriminant formula to a,b and to a,c₀ tests the same negative pair. Their discriminants differ by the square of their linear denominator ratio. If the first vanished identically, F(a,c₀) would vanish identically, contrary to the column assertion. On the c₀=∞ orbit one has ab+U=0 and F=[U(a+b)+V]², which is nonzero on that orbit. For the additive chart the same implication also follows from the cubic relation at the projective point c₀=∞. If such an orbit is outside the chart there is nothing to check.

Except at an absolutely bounded number of t over the algebraic closure, the divisor and its anti-diagonal translate have no common curve component inside the group. For each pair of components choose a point of the first component whose group orbit is not contained in the second. Such a point exists: every orbit is a full curve and neither component is one. The orbit has degree bounded independently of the chart (in group coordinates it is xy=constant or x+y=constant). Bézout bounds the number of intersections with the second component. Each point on this orbit determines just one translation parameter. The number of component pairs is bounded by the fixed bidegree. Boundary components are absent because the group chart boundary consists of coordinate lines and the divisor contains none.

## Two character estimates

For a permissible t, the projective pair of divisors meet in O(1) points by Bézout. On all but O(1) first-coordinate rows the product K_t(x,y)=χ(F(a,b)F(a',b')), where a',b' correspond to tx,t⁻¹y, is the character of a polynomial with eight distinct roots after ignoring removable chart poles. Concretely one substitutes a Möbius change into each quartic homogeneous form. Fourth powers of clearing denominators have character one away from the poles. The two sets of four projective roots on such a row are disjoint, because the global intersections have O(1) coordinates. For a fixed good row there are O(1) other good rows with identical eight roots. At any chosen root, the rows on which the original or translated form vanishes are bounded by the column degree; neither divisor contains its column. Thus all but O(q) row pairs give a product with a zero of odd order. Their quadratic-character correlation in the second coordinate is O(√q) by the multiplicative-character Weil bound. This reasoning works over F_q for all three group types: return to the original a,b parameter lines, where all rational group translations are fractional-linear transformations over F_q, using a representative matrix over F_q. The omission of a bounded number of pole values per row affects these sums by O(1).

Cauchy–Schwarz in the second coordinate now gives, for arbitrary weights |u|,|v|≤1,

    |Σ_{x,y} u(x)v(y) K_t(x,y)| = O(q^{7/4}).

For the bounded number of exceptional t, the trivial bound is O(q²). Write K(x,y)=χ(F(a,b)), extended by zero at any omitted parameters. For S=Σ f(x)g(y)h(xy)K(x,y), Cauchy–Schwarz along the product z=xy gives

    |S|² ≤ |H| Σ_t |Σ_{x,y} f(x)conj(f(tx))g(y)conj(g(t⁻¹y))K(x,y)K(tx,t⁻¹y)|.

It follows that |S|²=O(q^{15/4}) and |S|=O(q^{15/8}). The standard indicator (1+χ)/2, with its O(q) pair-incidence exceptions, completes the proof. The pair-note proof supplies the squarefreeness calculation and the [character-sum bound](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14).
