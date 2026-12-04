# Unbounded physical five-phase construction for flat-right records

For arbitrary ternary lists U,V, put X=1·U·3·V·1 and let Y be |X|−1 copies
of height one. W19FlatHardShape.triangle proves an exact triangle under
the original root-winning strategy if U contains a two and no three, and V
contains a two or a three. It allows arbitrarily many further threes and
arbitrary spacings. Its constructor returns all three actual ordered owner
trees and six exact gap projections.

Select the first two in U and a largest element d of V. Write

    X = 1 · L · 2 · M · 3 · N · d · T · 1.

The entries of L have height one; those of M have height at most two;
those of N,T have height at most d. The A tree alternates four spans,
each ending in a shared leaf. Their active height lists and maxima are

| Span | Heights | Maximum |
| --- | --- | --- |
| AB first | 1·L | 1 |
| AC first | L·2·M | 2 |
| AB second | M·3·N | 3 |
| AC second | N·d·T·1 | d |

The AB-only tail is T·1. Every active span directly emits its listed gaps,
while its other lane hears the single maximum. The two A views both
recover X. B emits the initial X segment on BC, seeds the penultimate
X gap before the first AB mark, closes it across a run of unit AB gaps,
and closes its final BC gap at height one. Its AB view is entirely flat.
C fits both required flat views in one level-one block.

W19FlatFiveTurns.ordered proves both incident standing-turn requirements
for each event with independent finite lengths in all five repeated
phases. At the intermediate return from C to B the clocks reset to even
parity in all three pairs. At the final C closure both incident clocks
are odd. The constructed A and B trees contain their complete unread
AB suffixes. W19FlatFiveOwners proves the actual trees' projections;
W19FlatFiveTriangle checks their common lengths and uses acceptsGaps'
physical schedule interface through W19GapSchedule.triangle.

## Relation to all flat Y

For any X choose q at its first maximum and p at its last maximum.
If S(q) holds, the checked first or crossing host supplies the triangle.
If U(p) holds, the checked last or reverse-crossing host does so.
If both tests fail, positivity makes each Y bound automatic. The S
failure gives X[0]<a<max(X) strictly before q; the U failure gives
X[last]<b<max(X) strictly after p. Over {1,2,3} this forces both
endpoints to be one, a=b=2 and max(X)=3. In particular X has the form
required by W19FlatHardShape, with a two in V after the last three.
The selected d in the checked proof may itself be a later three.

This argument covers every positive flat-right pair mathematically. The
native milestone here covers the hard-regime theorem, the physical
constructors and the original-game transfer. A single Lean theorem
identifying the global failure cases and dispatching all three branches
for arbitrary input X is still pending. Mixed right profiles are also
outside the coverage claim.
