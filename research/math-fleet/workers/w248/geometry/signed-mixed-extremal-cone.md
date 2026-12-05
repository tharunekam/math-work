# The mixed ancestor excess two occurs on entire cones at arbitrarily large principal levels

Let w=S T² S in SL₂(ℤ) with the original registered four-letter alphabet. For a residual radius r let C(r) count signed elements at distance |w|+r admitting a shortest spelling which starts with exactly this four-letter word. With F₀=0,F₁=1,

    C(0)=1,             C(r)=2F_(r+2)−2  (r≥1).

It follows that C(r)=C(r−1)+C(r−2)+2 at every r≥3. At each fixed r the identical numbers occur at every sufficiently large finite principal level n. Thus the additive two in the signed mixed-rank Hall theorem is forced at each residual radius r≥4 by the *whole* sector, for both even and odd moduli. For these entire sectors the one- and two-step right neighborhoods are exactly the two preceding whole sectors: they are contained in those levels by definition, and the exact equality above and the universal mixed upper bound force equality in both.

## Projective computation

Write s,t in PSL₂(ℤ). The s-first integral shortlex language is characterized by prohibiting ss, adjacent opposite translations, and tᵋ s tᵋ. After choosing the first translation sign, each subsequent translation has the same sign if there was no intermediate rotation and the opposite sign otherwise. This is the integral language previously proved in the W248 sharp-adjacent-growth analysis. The word s t² s is canonical. Count canonical residual strings y of length r for which concatenation has the full projective distance 4+r.

A word beginning in s cancels with the final s of w. Every word beginning in t⁻¹ extends: the concatenation is a legal canonical string, since the last translation of w is positive and the joining rotation changes its sign. For a word beginning in positive t the braid at the join gives

    w t = s t s t⁻¹ s.

This is itself canonical. If another letter follows it cannot be t⁻¹ in the canonical residual string y. If that next letter is s, the displayed terminal rotation cancels and the full length fails. If the next letter is t, the displayed expression followed by the rest of y is canonical, as its last rotation switches the sign from the preceding t⁻¹ to the next t. Thus at r≥2 the allowed residual strings are exactly all strings beginning in t⁻¹ and all those beginning t t. At r=1 both translations extend.

For a fixed initial translation the remaining r−1 binary choices encode s as one and translation as zero. They have no consecutive ones, and recover the translation signs uniquely. Thus the negative-initial contribution is F_(r+1). The positive contribution with a prescribed second translation is F_r, including the one-letter case by F₁=1. The projective cone size is F_(r+2). In particular both pure projective rays t^j satisfy |w t^j|=4+|j|. The same is true for w⁻¹ by conjugating with the marking reflection which exchanges t and t⁻¹.

## Exact signed correction

Every non-pure projective matrix has two signed lifts with the same length, since a shortest spelling uses a rotation whose sign can be flipped. The pure signed lifts T^j and −T^j have lengths |j| and |j|+2 in the integral group. For completeness, a word realizing the latter and projecting to t^j cannot be purely translating. In the free product C₂*C₃ with generators s and st, t^j has reduced syllable length 2|j|. A marked word of |j| letters containing s has unreduced syllable length at most 2|j|−1, so no such word reaches t^j. One extra letter is impossible by bipartite marking parity. Appending S² to the short lift realizes the two-letter delay.

The projective outputs w t^j are non-pure because the lower-left entry of the signed matrix S T² S T^j is 2. Thus the short residual T^j, and only that one of its two lifts, gives a signed geodesic with prefix w. Nor can a delayed *output* create a new signed sector child. If the projective output is t^j, its residual projects to w⁻¹t^j, which is non-pure and has length 4+|j| by the inverse-ray computation. Even the longer output lift has distance |j|+2, strictly below 4 plus that residual length. At every positive r precisely the two pure residuals of radius r remove one lift each from twice the projective answer. This proves the formula, including r=1.

For transfer to finite levels fix r and use entrywise boundedness of the finite integral ball of radius 4+r. For sufficiently large n its reduction to SL₂(ℤ/n) is injective, by choosing n larger than twice the largest absolute entry in the ball. All words of relevant lengths lift into that same ball, so the distances, prescribed initial spelling, and every sphere count in the argument are retained. This supplies both parities with no finite search extrapolation.

The supplied exact integer-matrix BFS checks the integral signed and projective formulas through a user-selected radius (default twelve). The earlier genuine n=51 witness shows in addition that expanding the allowed predecessor moves cannot universally remove the extra two. Neither example is a counterexample to the original full-sphere unimodality question.
