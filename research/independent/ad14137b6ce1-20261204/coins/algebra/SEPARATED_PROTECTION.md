# An improved dimension transfer for finite signed-difference gates

Let 0<d<2^l and m≥1. If there is an exact expansion d=P−N with at
most m powers of two of either sign at exponents 0,...,l, then one can
choose such an expansion and designate a sign satisfying both conditions:

1. The designated side has at least as many terms as the other side.
2. No two of its ordinary binary positions are adjacent.

For distinct candidate coin centers, a shortest-payment contradiction
requires only the designated (at-least-as-long) side to be protected.
Thus a gate that counts differences by the ordinary exact balanced budget
m can apply this stronger descending-prefix dimension bound to all the
same counted differences.

## Proof

Carry repeated same-sign terms and cancel opposite signs. If a carry
temporarily goes above position l, write P=p·2^l+x and N=n·2^l+y
with 0≤x,y<2^l. Since d is positive and less than 2^l, p−n is either
zero or one. Replace the high parts by none or by a single positive
2^l respectively. Each sign count cannot increase. This normalization
handles any intermediate expansion in the proof.

Among the feasible disjoint ordinary masks in positions 0,...,l,
first minimize their total number of terms. Subject to this, maximize
the ordinary numeric quantity P+N. No negative bit can occur at l.
Positive bits at both l−1 and l are also impossible: even using every
remaining bit negatively leaves a difference strictly greater than 2^l.
Thus the following rewrite never introduces an exponent greater than l
before any secondary carrying.

Suppose the positive mask contains a run of at least two consecutive bits.
Choose its top two positions a,a+1, whose successor a+2 is not positive.
Replace these bits by +2^(a+2)−2^a. Before any other normalizations,
the positive count drops by one and the negative count rises by one.
If the negative count before the rewrite was below m, this is feasible.
If a+2 was negative, cancellation strictly lowers the total number of
terms, contradicting the first extremum. Otherwise no overlap occurs
and the total number of terms is unchanged while P+N increases by 2^(a+1),
contradicting the second extremum. Consequently a positive adjacency
requires an original negative count exactly m. The symmetric argument
works for a negative adjacency.

The chosen positive and negative masks cannot both have adjacencies.
Take the top two bits of one run of each sign and apply the two rewrites
simultaneously by first removing all four original terms and then inserting
the four replacement terms. The four removed positions were distinct.
Both raw sign counts are unchanged and remain at most m. If there are
any repeated or opposing terms, carrying or cancellation strictly lowers
the total number without increasing either sign count, a contradiction
after the high-part normalization above. Otherwise the new masks still
use positions at most l, and P+N strictly increases, also impossible.
This simultaneous argument also covers adjoining opposite-sign runs.

If neither sign has adjacent bits, choose any longer side. If one sign
does, the other is adjacency-free and has exactly m terms, so it is
at least as long. This proves the claim.

## Corridor transfer and room

Suppose two actual centers have a normalized separation d, the dyadic
grid step is Q, and B/Q=2^s. Attach the two sign masks to the centers
in the order that makes the targets equal. Adjoining the designated
mask in decreasing order, its q-th largest bit has exponent

    e ≤ l−2(q−1),    j=log₂(B/(2^e Q)) ≥ s−l+2q−2.

The less expensive side also has ≤m terms but requires no intermediate
protection. The compared multisets are distinct if the residual digits
are strictly below B and the distinct centers are at least B. A failure
on the designated side yields the standard height-q ray in the improved
dimension j. The protected prefix's physical value is at most

    2^l Q · (4/3)(1−4^(−q)),

by geometric summation of the separated positions. Whole-mask room can
use (4/3)·2^(l−s) in units of B in place of 2·2^(l−s). These bounds
do not replace the candidate-window travel or the lower corridor room.

Writing the parent and child defects as D=s−h and D'=j−q, the protected
transition gives D'≥s−l+q−2. Fractional transitions independently have
D'≥D+1. Even with this improvement a protected transition at q=h−1
can reset D if l>2h−3. There is no proof here that D increases at
every edge. A sufficient condition for dimension j≥3q+1 for all
q≤h−1 is l≤s−h−2. This enlarges the old unconditional safe choice
l≤s−2h.

The accompanying naive enumeration verifies equality of the optimal
balanced radii with and without this designation for every positive
word through width eleven, including a possible positive terminal carry.
This finite audit is separate from the general proof.
