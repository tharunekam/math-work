# Crossing hosts at every positive index

W19CrossHostTriangle.triangle proves the full S(q) construction for a
winning positive fixed-record inside game and every index 0<q<|X|.
Its mathematical hypotheses, in zero-based indexing, are

1. Every height of X strictly before q is at most X[0].
2. Every height of X after index 0 is at most X[q].
3. Every height of Y strictly before q is at most the last height of X.

The lengths satisfy |X|=|Y|+1. The Lean parameterization is
X=u::(U++h::S), Y=v::(V++R), q=1+|U|, |U|=|V|, |S|=|R|,
with wholePrefix++[w]=X. The three bounds are on U against u, on
U++[h]++S against h, and on v::V against w.
For q=0 the independent W19FirstHostTriangle.triangle already handles
the maximal-first-gap case, for any Y. No earlier S(q) module or
certificate enumeration enters the proof.

W19CrossHostTriangle.realize produces all three actual owner trees, their
six exact physical gap profiles, and their standing-turn certificate.
W19SharedLeafSpan computes the two projected profiles of each nesting
interval. W19ClockWordPhases implements all eight parity states, proves
an abstract run gives valid natural-clock turns, and composes repeated
mask sequences. W19CrossHostTurns.ordered certifies every physical
step, including the transitions where an unmarked incident game waits.
The arbitrary winning strategy is used only after the schedule and
the exact two records have been verified, by W19GapSchedule.triangle.

## Handoff boundary

The unrestricted inside game and even the complete realizability
classification for common positive finite X,Y remain open here. The
S(q) bounds are sufficient for this constructor. Triangle avoidance
forces rejection of every S(q) and the other verified sufficient
families, but that implication cannot be reversed.

For example, X=(1,2,3,2,1), Y=(1,1,1,1) passes the endpoint,
neighbor-peak, no-deletion and maximum-run necessary tests for avoidance.
Its only possible S(q) host is the middle 3, and the prefix contains a
2 above its initial 1. Both adjacent Y heights are below 3.
NESTING.md records success of other schedules on this profile. Thus
those necessary tests alone cannot close the classification.

The strict-height corollary for the left endpoint from NESTING.md
remains to be formalized: if Y is nonempty, max(Y)<X[0] and
max(Y)≤X[last], take q at the first global X maximum. Failure of the
first S(q) bound would yield four strictly ordered heights by placing
a Y value below X[0], a larger intermediate X value before q, and
the first maximum at q. The other two bounds follow immediately.
The corresponding U(p) interior physical construction and an argument
for unrestricted mixed Y profiles also remain. This checkpoint makes
no upstream theorem or PR-completion claim.
