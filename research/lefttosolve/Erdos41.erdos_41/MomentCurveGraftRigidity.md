# Exact compatibility of a cubic moment block with an old colour

Let K be a finite field of order q and characteristic p>3. Put γ(t)=(t,t²,t³), G=γ(K), and V={(0,0,z):z∈K}. The group law is vector addition. Write 2E for unordered two-term sums, with repetitions allowed. The first three moments recover the multiset of three parameters by Newton's identities, so G is B₃.

**Full block.** For every q≥11 one has K³∖(2G−2G)=V∖{0}. This holds in both small characteristics 5 and 7 whenever K properly extends its prime field. At q=5,7 the complement has the additional vectors (A,B,C) with A≠0 and 8AC=5A⁴+6B². The proof of this classification below uses only field arithmetic and counting on odd cycles.

**Deleted block.** Let E=γ(K∖R), t=|R|, and suppose
```
8t < q−3−2√q.
```
Then the complement of 2E−2E consists exactly of V∖{0} and the ordered nonzero secants γ(u)−γ(v) for which u or v belongs to R. Its cardinality is q−1+t(2q−t−1). In particular no other direction disappears after deleting almost one eighth of a large field curve.

**Tagged graft.** Under the same inequality, (0,F)∪(1,E) in (Z/4Z)×K³ is B₃ precisely in the following cases.

* F is a B₃ subset of one translate of V.
* F=b+εγ(S) for some b∈K³, ε∈{1,−1} and S⊆K with |S∖R|≤1. In this case |F|≤t+1.

For the full block with q≥11 the first case alone suffices, since the second case has at most one old point. The statement concerns equality in this finite additive group. It describes an obstruction to graft arguments that certify integer sums by these modular coordinates.

## Parametrizing the difference of two pairs

For a pair with first two moments s,z, its third moment is (3sz−s³)/2. A pair of field parameters with those moments exists exactly when 2z−s² is a square, with zero allowed. A target d=(A,B,C) asks for the shifted moments (s+A,z+B) of another pair and a third-moment difference C. If A=B=0 then necessarily C=0. If A=0 and B≠0, take s=2C/(3B); the two discriminants differ by 2B. Every nonzero scalar is a difference of squares, giving a choice of z.

Suppose A≠0. The third-moment equation determines
```
z=s²+(A−B/A)s+(2C−3AB+A³)/(3A).
```
Put y=s−B/A and κ=4C/(3A)−A²/3−(B/A)². The two discriminants are (y+A)²+κ and y²+κ. Distinct admissible y give distinct unordered-pair representations of d. Moreover κ=0 exactly when d is a secant: its uniquely determined endpoints are u=(B/A+A)/2, v=(B/A−A)/2. Thus there is at most one secant lift C over a given (A,B).

## An elementary all-field classification

For κ=0 all y work. Otherwise put S={y : y²+κ is a square}. The hyperbola w²−y²=κ has q−1 pairs by parametrizing w+y∈K*. Consequently |S|=(q−1+z₀)/2, where z₀∈{0,2} counts solutions of y²=−κ. If no y and y+A are both in S, then S is independent on each of the q/p cyclic A-orbits. Each odd cycle admits at most (p−1)/2 such points. This is impossible when q>p, or when z₀=2.

It remains to consider q=p, z₀=0, and |S|=m=(p−1)/2. In the A-step cyclic ordering the gaps of S are at least two and total p, so exactly one gap has length three, and all others have length two. Since S=−S, reflection exchanges its first and last points bordering that gap. Thus
```
S={ (2j−(m−1))A : 0≤j<m }.
```
For p≥5, parametrizing the above hyperbola gives Σ_S y²=κ/4: each y has two values of w, and the nonconstant powers u²,u⁻² sum to zero on K*. The displayed progression has second moment A²m(m²−1)/3=A²/8. Hence κ=A²/2. For p≥7 the fourth moment from the hyperbola is −3κ²/16. The progression gives A⁴m(m²−1)(3m²−7)/15=−5A⁴/32. Substitution forces 7A⁴=0. Thus every p≥11 is saturated. In F₅, S for κ=A²/2 is A·{1,−1}; in F₇ it is A·{0,2,−2}. Both miss their A-translate. The exceptional equation κ=A²/2 is equivalent to 8AC=5A⁴+6B², completing the classification.

## Robustness and exact deleted directions

For a nonsecant d with A≠0, κ≠0. Write f=y²+κ, g=(y+A)²+κ, and let χ be the quadratic character with χ(0)=0. The number of admissible y is at least Σ(1+χ(f))(1+χ(g))/4. Each individual quadratic sum is −1 by the hyperbola count. If f,g have a common root, it is the single root −A/2. Removing its square factor leaves a squarefree monic quadratic, giving Σχ(fg)≥−2. If they have no common root, w²=fg is a smooth genus-one curve after adding its two rational points at infinity. Hasse's bound gives Σχ(fg)≥−1−2√q. In all cases d has ≥(q−3−2√q)/4 distinct representations. For A=0, B≠0 the discriminants are z′ and z′+2B as z′ varies; the same indicator bound gives ≥(q−1)/4 from the squarefree quadratic character sum. [Hasse's theorem, §7.6](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/Lingen/result.pdf#page=39)

For a nonsecant each representation has disjoint positive and negative supports, since a cancellation would make d a secant (or zero). A specified curve point occurs positively in at most one such representation: cancelling that point between two representations of d would give an equality of triples, forcing equality of the remaining positive point and of the unordered negative pair by B₃. The same argument holds negatively. Deleting one curve point destroys at most two representations, so all these directions survive under the stated inequality. For a true secant γ(u)−γ(v), B₃ forces every representation to use u positively and v negatively: adding the opposite endpoint to each pair gives equal three-term multisets. If both remain, a repeated common summand gives a representation. The vertical directions were already absent from the full curve. Ordered secants are distinct by their first two coordinates. Counting the incident secants proves the complement formula.

## Characterizing all possible old sets

The two-new, one-old comparison forces every nonzero F difference into the complement just computed. If two different old vertices have the same first two coordinates, an outsider would give two nonvertical secants with the same first two coordinates and different third coordinates, impossible by uniqueness of the secant lift. In that case F lies on one vertical line.

Otherwise every nonzero F difference is a secant. Fix f₀. Write each other f−f₀=γ(u_f)−γ(v_f) with u_f≠v_f. For two such points, if neither the heads nor the tails agree, their difference is a proper two-pair representation of a secant, contradicting the three-term cancellation above. Thus each two directed pairs share a head or share a tail. Such a collection has either one common head or one common tail: two different heads force a common tail to which every third pair is incident in its tail. It follows that F is a translate of γ(S) or −γ(S), including its basepoint. Every pair of S must meet R, since its secant is absent from 2E−2E. Equivalently |S∖R|≤1.

The translation-or-reflection statement for a clique of integer B₃ differences also appears as Claim 2 in the work of Girão, Illingworth, Powierski, Savery, Scott, Tamitegama and Tan. [Integer clique classification](https://people.maths.ox.ac.uk/savery/Papers/inducedinduced.pdf#page=8)

Conversely the Z/4Z tag separates all four possible counts of fresh summands. A vertical F allows recovery of the new pair from its first two moments, or of the singleton new site from its first moment. The remaining equality belongs to F. For F=b±γ(S), move the translated terms and apply B₃ of the full curve to the resulting three-term equality. A nontrivial swap between the two colours would require two distinct parameters in S∩(K∖R), contrary to hypothesis. This proves sufficiency in both cases, including repeated summands.

The executable [moment_curve_signed_complement.js](moment_curve_signed_complement.js) directly enumerates both pairs and checks every coordinate vector over eleven fields through order 49. It also compares all missing directions after sample deletions in the range of the robust theorem. The [complete regression output](receipts/moment-curve-signed-complement.json) is independent of the discriminant parametrization.
