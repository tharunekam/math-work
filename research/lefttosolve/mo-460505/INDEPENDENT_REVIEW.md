# Independent review of the involution obstruction

**Verdict.** The incidence and group arguments prove all three stated conclusions. In a finite Steiner triple system with every triangle hull of size 13, the automorphism group order has 2-adic valuation at most one. If the system has 133 points, its automorphism group has odd order. The sign obstruction also holds for every uniform triangle-hull size congruent to 5 modulo 8, and in this range an involution in an ambient system larger than a plane fixes a whole plane pointwise.

I checked the manuscript with SHA-256 `f06bbfb010b823ebb6258992c67bf4ed4d430908abd68ae964ddda0f9bac550a`, including its extension to other plane sizes. The registered existential theorem remains open in this work. [Reviewed manuscript](https://github.com/tharunekam/math-work/blob/1c4a118cd8bf37c4c35a56ae10cb68fd7600a3fd/research/lefttosolve/mo-460505/INVOLUTIONS.md)

## Geometry of the hulls

A line and a point outside it determine the hull of any two points on that line together with the outside point. Every plane that contains this triangle contains its hull. Equality follows because both finite sets have the common plane size. Two distinct intersecting lines therefore determine a unique plane. An automorphism takes the hull of a set to the hull of its image, so the unique plane spanned by invariant intersecting lines is invariant.

For a nonidentity involution, its fixed set is proper and line-closed. For a point outside a closed set of cardinality $f$, the third point on each of the $f$ joining lines lies outside the set, differs from the chosen outside point, and differs for different joining lines. This gives $2f+1\le v$. A transposition pair has a fixed third point on its line, proving that a nontrivial involution has at least one fixed point even before using parity.

## The singleton fixed set and the local pencil

In a 13-point plane a nontrivial involution fixes at most six points. The fixed set is odd in size. A nonsingleton closed set is itself an STS, so its unordered pairs decompose into triples of pairs, excluding size five. Size three means a fixed line.

Suppose instead there were just one fixed point $c$. Then each transposition pair lies on a line with $c$. The other 20 lines have no fixed point, cannot be invariant, and split into ten two-line orbits. Each such line uses three different moved pairs. Label the two elements of each pair with opposite signs. In each representative line the number of edges joining opposite signs is zero or two. Given two different moved pairs, exactly two of the four edges between them join opposite signs. These two edges are disjoint conjugates. The lines supporting them do not contain $c$, are distinct since one three-point line cannot contain four endpoints, and form a single orbit. Hence the pair of moved pairs contributes exactly one edge across any system of orbit representatives. Summation would give $\binom{6}{2}=15$ for an even total. This excludes the singleton case without depending on the choices of signs or representatives.

With three fixed points, there are five transposition pairs. At a point of the fixed line, the five other incident lines are permuted in one- or two-element orbits. The invariant ones are exactly the lines carrying a transposition, so their number is odd and positive. Each transposition belongs to exactly one such line and has exactly one fixed midpoint. The three positive odd counts sum to five and are consequently $1,1,3$.

## From one invariant line to the global sign

Select a moved pair, its fixed midpoint $c$, and its invariant line $e$. A second external invariant line $e'$ through $c$ uniquely spans a plane with $e$. The restriction is nonidentity because the endpoints of $e$ are interchanged. In the 13-point case the local count at $c$ is at least two and therefore three. There is exactly one third external invariant line $e''$ through $c$ in that plane. The plane spanned by $e$ and $e''$ is the same plane, so applying the partner rule to $e''$ returns $e'$. This proves the required fixed-point-free pairing, also covering the empty set of other lines. The number $d$ of external invariant lines through $c$ is odd.

All lines through $c$ containing moved points partition the moved points into pairs. A line through $c$ that contains a second fixed point contains only fixed points. Thus the number of lines in this pencil equals $(v-f)/2$, which is also the number of transpositions on the full point set. The involution permutes the pencil with exactly $d$ invariant members, so $(v-f)/2$ is odd. By Cauchy's theorem, the sign kernel of the finite automorphism group has odd order. Its index is one or two. The argument is vacuous for a system with no involutions, and the pencil with one external line is already covered.

## Fixed-set sizes and the order 133 calculation

If $v$ exceeds one plane and only $c$ is fixed, every moved pair lies on a line through $c$. All the lines through $c$ are then invariant. Two of these lines span a plane with just one fixed point, contradicting the local result.

If the fixed set is a line $F$, every plane through $F$ is invariant. For any point $y$ of that plane outside $F$, the midpoint of $y$ and its conjugate lies in $F$, so closure puts the conjugate in the same plane. The planes through $F$ partition the outside points, with at least two planes because $v$ is larger than one plane. Fix $c\in F$ and choose an external invariant line through $c$ in each of two distinct such planes. The span of the chosen lines is an invariant plane with nontrivial action. Its three fixed points lie in $F$ and exhaust $F$. Uniqueness of the plane spanned by $F$ and either chosen line now identifies both original planes, a contradiction.

At $v=133$, the fixed set has odd size $f\le66$. Four fixed points include a triangle and force a full 13-plane, excluding $4\le f\le12$. A larger fixed set inherits the same triangle hulls by line closure. Its STS conditions give $f\equiv1,3\pmod6$, and the planes through any line partition the outside points into tens. The only possible $13<f\le66$ are $33,43,63$. Ordered noncollinear triples count the planes with denominator $13\cdot12\cdot10=1560$. I independently obtained the following divisions.

| $f$ | $f(f-1)(f-3)$ | Quotient by 1560 | Remainder |
| --- | --- | --- | --- |
| 33 | 31,680 | 20 | 480 |
| 43 | 72,240 | 46 | 480 |
| 63 | 234,360 | 150 | 360 |

Thus none supports the required integer plane count. Sizes one and three were already excluded. At size 13 the involution would move points in 60 transpositions, contradicting the odd-sign result. Cauchy's theorem gives odd automorphism-group order.

## Plane sizes congruent to 5 modulo 8

Write $m=8s+5$. A nontrivial restriction to an invariant plane can have at most three fixed points. Any four points include a noncollinear triple, and if fixed, that triple generates the whole plane pointwise. There must be one or three fixed points by parity. With one fixed point there are $4s+2$ moved pairs. The same orbit count of opposite-sign edges forces $\binom{4s+2}{2}$ to be even, whereas it equals $(2s+1)(4s+1)$. Thus the fixed set is a line. At any point of it, the $(m-3)/2=4s+1$ incident lines outside the fixed line are permuted by the involution, and a positive odd number are invariant.

For a chosen external invariant line $e$ through a midpoint $c$, group every other external invariant line through $c$ by its unique plane with $e$. In each nonempty group the number of lines equals the plane's odd local count minus one. Hence all these disjoint groups have even size. Adding $e$ gives an odd pencil, and again the total number of ambient transpositions is odd. The exclusions of global fixed sets of sizes one and three use only uniqueness of planes, the local fixed-line result, and positivity of the local external counts, all valid here. If $v>m$, the remaining fixed set contains a triangle and therefore its entire $m$-point hull pointwise.

## Scope of the review

The source asks whether there exists a finite, four-generated, three-dimensional balanced Lobachevsky linear space. The paper treats obstructions in the line-size-three subclass with specified triangle-hull sizes. An odd-order automorphism group, including the trivial group, is compatible with existence. The argument supplies neither a witness nor a contradiction for all groups or all admissible parameters. The accompanying Lean file verifies numerical and parity implications of incidence hypotheses. The incidence proofs and their connection to the automorphism group were checked here as ordinary mathematics. [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/72672) · [Original question](https://mathoverflow.net/questions/460505/existence-of-finite-3-dimensional-hyperbolic-balanced-geometry)
