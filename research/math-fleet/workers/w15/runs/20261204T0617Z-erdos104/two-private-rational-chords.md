# Rich unit circles with two rationally scaled and oriented chords

Let P be a set of n distinct planar points, identified with complex numbers, and put H=Q×·μ∞, the group of nonzero rational multiples of roots of unity. At each site p choose at most L≥1 multiplicative cosets αH in C×. A directed chord p→q qualifies if q−p belongs to one of the cosets chosen at p. Thus the orientation and scale for measuring directions and lengths can vary by site and coset. An undirected chord qualifies when either orientation does.

The number of distinct unit circles containing a triple of sites for which at least two of the three chords qualify is

    O(n^{3/2} (L + sqrt(log(2n)))).

The two chords may use different pins, different choices of scale and different orientations. Their common vertex is the shared endpoint of the two chosen edges of a single contact triangle. Further contacts on the circle are allowed.

## Two fixed tails have a bounded number of common heads off their line

Fix distinct p₁,p₂ and nonzero α,β. Write X for the common heads satisfying q−p₁∈αH and q−p₂∈βH. We prove that |X outside line(p₁,p₂)|≤720. If X has fewer than two members this holds immediately. Otherwise fix distinct q₀,q₁∈X and, for j=0,1, write

    q_j−p₁=αs_jζ_j,    q_j−p₂=βt_jη_j,

with s_j,t_j nonzero rational and ζ_j,η_j roots of unity. For any q∈X use the corresponding notation s,ζ,t,η without an index. Equality of the two expressions for (q−q₀)/(q₁−q₀) gives

    (tη−t₀η₀)(s₁ζ₁−s₀ζ₀) − (sζ−s₀ζ₀)(t₁η₁−t₀η₀) = 0.

On expansion, two terms cancel. Four remaining terms involve ζ or η; the other two, independent of q, have sum

    s₀t₁ζ₀η₁ − t₀s₁η₀ζ₁ = (p₂−p₁)(q₁−q₀)/(αβ) ≠ 0.

All six terms are rational multiples of roots of unity. Decompose this list of terms into minimal nonempty vanishing subsums. At least one subsum includes both a fixed and a variable term, because the two fixed terms have nonzero sum and are individually nonzero. Mann's theorem for a relation with at most six terms gives a quotient in μ₃₀ between the roots occurring in these two terms. Thus either ζ or η lies among a bounded list determined by p₁,p₂,α,β,q₀,q₁ and the two chosen representations. For each type of variable there are two fixed terms, two possible terms involving that variable and 30 possible quotients, yielding at most 120 directions. In particular X is covered by at most 240 lines through the two fixed pins. This argument permits repeated roots among the displayed terms: Mann's theorem applies to the indexed minimal subsum as written.

On a candidate line ℓ through p₁, the condition at p₁ implies X∩ℓ lies in a rational affine line p₁+uQ, with u fixed by the direction of ℓ and α. Indeed the two possible roots specifying an unoriented line differ by a sign. Suppose p₂ is off ℓ. If X∩ℓ contains two points v₀,v₁, then every other v in it has v=(1−a)v₀+av₁ for some a∈Q outside {0,1}. Write v−p₂, v₀−p₂ and v₁−p₂ as β times rational multiples of roots of unity. Subtracting p₂ in the affine relation gives a three-term rational relation among those roots. It is minimal since all coefficients are nonzero and no two of the directions are parallel over the reals, as p₂ is off ℓ. Mann's theorem puts all three roots in one coset of μ₆. Therefore, if there are at least three such v, every direction from p₂ to a member of X∩ℓ lies in one fixed coset of μ₆. These six directions give three unoriented lines; each intersects ℓ at most once. Hence |X∩ℓ|≤3. The argument with the pins exchanged treats the candidate lines through p₂. Only their joining line was excluded, proving the uniform bound. For at most L cosets at each tail the bound is 720L².

Mann's theorem in the form used here is Theorem 3.1 of R. Schwartz, J. Solymosi and F. de Zeeuw, [Rational distances with rational angles](https://arxiv.org/pdf/1008.3671).

## Counting chords and circles

Call a line heavy if it contains at least t=ceil(3√n) sites. Delete all directed qualifying arcs whose endpoints determine a heavy line, and write d(y) for the number of incoming arcs at y in the remaining graph. The noncollinear instances in the sum of binom(d(y),2) over y number O(L²n²) by the two-tail lemma. A collinear instance lies on a unique light line. If s(ℓ)=|P∩ℓ|, the number of such instances is at most the sum of s(ℓ)³ over lines with 2≤s(ℓ)<t. By the Szemerédi–Trotter theorem the number of lines containing at least m≥2 sites is O(n²/m³+n/m). For the dyadic bin m≤s(ℓ)<2m the preceding sum contributes O(n²+nm²). Summing over powers of two up to t gives O(n²log(2n)+nt²)=O(n²log(2n)). Thus

    Σ_y binom(d(y),2) = O(n² (L²+log(2n))).

The inequality d≤1+sqrt(2 binom(d,2)) and Cauchy–Schwarz bound the number of surviving directed arcs by O(n^{3/2}(L+sqrt(log(2n)))). For the rich-line form of the incidence theorem see Theorem 2.1 of [Extensions of a result of Elekes and Rónyai](https://doi.org/10.1016/j.jcta.2013.06.004).

For each counted unit circle choose one contact triangle and two qualifying edges of that triangle. A chosen edge on a light line contributes a surviving arc. Any arc accounts for at most two unit circles, because the two perpendicular bisector intersections with the unit circle about one endpoint are the only possible centers.

It remains to count circles whose two chosen edges lie on heavy lines. Let p be the shared vertex of the two edges, let q,r be their other vertices and let ℓ=line(p,q), ℓ′=line(p,r). Their three sites lie on a unit circle and are distinct, so they are noncollinear. In particular ℓ and ℓ′ are distinct and nonparallel, and the ordered pair of lines determines the sole possible shared vertex p. Disregard a pair if its intersection is not a site. For a fixed ordered pair choose the smaller of the two line occupancies. There are at most min(s(ℓ),s(ℓ′)) choices of the other endpoint of the chosen edge along this smaller line. That endpoint and p determine at most two possible unit circles, independently of the third endpoint. Hence the fixed line pair contributes at most 2 min(s(ℓ),s(ℓ′)) distinct circles.

The number h of heavy lines is O(√n) by the same rich-line estimate. For a site x incident to d_x heavy lines, d_x≤1+binom(d_x,2). Since two distinct lines intersect at most once, Σ_x binom(d_x,2)≤binom(h,2), giving Σ_{ℓ heavy}s(ℓ)=Σ_x d_x=O(n). Summing the fixed-pair bound over all ordered heavy pairs therefore gives O(h Σ_ℓ s(ℓ))=O(n^{3/2}). Combining this with the surviving-arc count proves the asserted bound on actual circles.
