# Duplicating a shared first leaf

W19UnitPrefixGraft.graft extends any physical schedule whose first actual
leaf in each of A, B and C has mask both. For every n≥0, it produces a
physical schedule for the two profiles 1ⁿ++X and 1ⁿ++Y. The initial
schedule can have arbitrary length, tree shapes, legal itinerary and
positive projections X,Y. W19UnitPrefixGraft.entry supplies a checked
event word with exactly the Architect records of the extended profiles.

The construction duplicates the first leaf within its existing innermost
block while preserving its mask. The two views therefore retain the same
opening height three, read one extra boundary of height one, and then
read every original gap. One round processes the new leaves in A,B,C
order. Both incident standing turns hold before each move. Every pair
clock returns to even parity after increasing by two, and all three
opened cursors have exactly the old pending masks. Clock rebase replays
the original itinerary. Iteration gives any prescribed number of unit
gaps; zero copies gives the original schedule.

Positive records alone do not ensure shared first leaves. In the checked
W19UnitPrefixGraft.firstOnlyExample the two leaves in a single block
have masks first, both. Duplicating the first leaf changes the first
view from [1] to [1,1]; the second view still has no inter-leaf gaps.
The sufficient hypothesis concerns the actual leaves of the chosen
three witness trees. No conclusion about all words with those records
or arbitrary non-unit prefixes is required.
