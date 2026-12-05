# Capacitated predecessor matchings on the actual strict side of a marked edge

At every even n fix the registered signed rotation S and write A_d={x: |x|=d, |S⁻¹x|=d+1}. Compare two such levels using genuine single-generator steps as seen from either end of the marked edge. For X⊆A_d, let N(X) consist of y∈A_(d−1) for which at least one of the following holds with a marked generator j:

* x=yj for some x∈X;
* x=jy for some x∈X;
* S⁻¹x=jS⁻¹y for some x∈X.

In the third comparison the two far representatives have original distances d+1 and d. In matrix coordinates it suffices to supplement the usual left and right moves by the two left transvections S T^±¹ S⁻¹.

Let A be the final exponent with positive central delay at this even level (n>2). For **every subset** X and d≥max(3,A+2),

    F_d |X| ≤ F_(d+1) |N(X)|.

For every d≥3, without any threshold on the cutoffs,

    |X| ≤ [F_(d+1)/F_d](|N(X)|+2)+2.

For the projective strict s-sector the exact zero-error inequality holds at **all** d≥3. The exact subset estimate implies a fractional transport of one unit from every child to its allowed physical parents, with capacity F_(d+1)/F_d at each parent. This is the ordinary capacitated Hall theorem after clearing denominators. Iterating through successive zero-error layers gives the telescoping ratio F_(u+1)/F_(v+1) on the full set of reachable predecessors at radius v starting from radius u.

## Why the full-sector proof restricts to arbitrary subsets

Use the sign-marked canonical-word allocation in folded-edge-sharp-ratio.md at b515e16d4a4dee65752dc216f926f6dd5d43fad8. Select all distinguished initial-sign spellings of each x∈X. For parents, take all sign copies of every physical vertex in the near/far predecessor set and give each copy its balanced capacity divided by that parent's number of allowed initial signs. The original prefix is a right predecessor, and a word starting with two translations has an ordinary left predecessor. For a folded word x=t^e s v the folded parent z=t^(−e)v satisfies sx=t^(−e)sz; it is a left predecessor of the far representative. All three projections therefore belong to N(X).

The only underfunded incidence remains a folded word with a single initial sign arriving at a double-sign parent. At that same marked parent the ordinary incoming edge is absent even from the unrestricted finite canonical language (the other starting sign cancels). Its unused suffix share covers the deficit. This credit is available whenever its parent is selected, independently of which children belong to X. Summing capacities proves the projective subset assertion. At odd levels the same argument gives an additional η_d per distinct horizontal ordinary parent reached, as in the scalar theorem.

## Pullback to the signed rotation edge

When the central delay is two at exponent k, the short pure lift T^k is a strict signed point of radius |k|_n. In its rotation square the extra signed strict point at radius |k|_n+1 is S⁻¹T^k. The projective point st^k underlying the latter is on the other side of the projective edge. The strict projective point t^k lacks exactly one of its two usual signed strict lifts. The other points in this square and all squares with two equal-height lifts give the ordinary doubled projective count. In particular, at any fixed radius:
there are at most two signed strict children outside the projection onto the projective strict sector, and at most two missing signed lifts of projective strict parents (one per pure exponent sign). This is the physical content of the signed correction polynomial, including the single even antipode.

Remove any exceptional children from X. Let X₁ denote the projective strict points with at least one remaining child and X₂ those with both. Applying the projective subset estimate to each gives |X₁|+|X₂| ≤ r(|N_p(X₁)|+|N_p(X₂)|). For each projective predecessor incidence one of the three displayed generator operations is fixed. Its group operation is a bijection of its two central lifts. The signed neighbor set therefore contains at least one lift over N_p(X₁) and two over N_p(X₂), except for genuinely missing strict parent lifts. This proves the uniform bound including the two discarded children and two possible missing parents. At d≥A+2 neither kind of loss can occur: an extra child has radius k+1≤A+1 and a missing parent has radius k≤A. For n=2 projection changes nothing.

## Exact physical checks and the need for the far representative

The accompanying maximum-flow program directly constructs the actual signed matrix groups with both signs, tests all 281 occupied sector comparisons d≥3 at every even modulus 2,…,40, and tests integral radii 3,…,18. All these finite near/far flows saturate, including the early ranks at which the general signed subset proof permits an additive loss. A zero-error signed subset theorem at every early finite layer is unresolved.

Using **only** near-representative left and right steps can fail even in the integral group. At d=7 the stored list has 34 actual strict signed children and just 20 distinct near-representative parents. Since 13·34>21·20, their optimal Hall comparison fails. This is an obstruction to the all-subset statement even though the total integral sector sizes are exactly 84 and 52. It also occurs at every even n≥28: every comparison needed to determine the radius-seven sector and its near predecessors takes place in the integral radius-eight ball, whose entries have absolute value at most 13. Reduction is injective there if n>26. The JSON file gives every matrix in this witness and its complete near-neighbor set. The extra far-representative steps above are actual marked steps and repair this particular cut.
