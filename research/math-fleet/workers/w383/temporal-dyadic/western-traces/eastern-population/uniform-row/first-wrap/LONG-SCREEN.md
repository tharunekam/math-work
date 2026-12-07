# First-wrap comparison through 1,073,741,824 sites

For the singleton Rule 30 orbit, let C(n) be the black indicator at the origin on the line at time n. Let R(n) be the corresponding first-wrap observation on the n-site ring seeded by one black site. For 1 ≤ n ≤ 1,073,741,824, equality occurs exactly at n=8. The following argument also bounds the upper natural density of equality by 7/2³³ using four previously published record positions, and by 7/2²⁹ using this finite enumeration alone.

The exact light-cone argument is in FIRST-WRAP.md. Every odd n has C(n)≠R(n). For n=2m>0, write b_j(t) for the singleton cell at spatial position t−j. Equality requires b_(2i+1)(m+i)=0 for every i<m. These bits are generated from b_0=1 and the other initial bits zero by the right-front recurrence b_j(t+1)=b_j(t) XOR (b_(j−1)(t) OR b_(j−2)(t)). A closed prefix of columns can therefore be tested using only that prefix.

The two implementations in check-wrap.mjs give eight possible residues for m modulo 2²⁵ from tests i=0,…,30, with the small-m startup checked separately. Through m=2²⁹ inclusive the eight classes have 129 representatives. The four-word, 128-column update in long-screen.mjs and the independent column-by-column exclusive-prefix XOR in temporal-replay.mjs give exactly the same first-witness histogram. Their counts for i=31,32,33,34,35,36,37,38 are 64,12,24,14,10,1,1,1. The two remaining inputs are 0 and 4. The former is excluded by n>0. Direct cyclic and infinite simulation confirms equality at n=8. It also has an all-time witness: the seventh left-front column is white from time zero onward, as can be verified by the two alternating eight-bit prefixes in AdjacentDelay.lean.

At t=2²⁹ the first 70 front columns have returned exactly to the initial state. The four unsigned 32-bit words at that time are [1,0,1969822528,3152838675]; the low six bits of the third word vanish. Determinism makes 2²⁹ a common period of the first 70 columns. The tests through i=34 hence leave at most these 14 residues for m modulo 2²⁹:

0, 4, 16777216, 41943044, 56623108, 123731972, 150994944, 190840836, 260046848, 442499076, 444596228, 469762052, 486539264, 526385156.

This gives upper natural density 14/(2·2²⁹)=7/2²⁹ among positive n. As in ODD-RECORDS.md, each subsequent *odd* record splits every still-admissible older phase into two lifts with opposite values for the new tested column. Eric Rowland, “Local Nested Structure in Rule 30”, printed page 4, lists four subsequent odd records at columns 77,79,91,93. Intervening tests only remove phases. These published inputs give 7/2³³, about 8.15·10⁻¹⁰. Neither estimate proves that the exceptional set has density zero.

The state test at the period boundary is an ordinary executable finite certificate. The two independent large-range programs ran and their outputs agreed. Source-level Lean proofs of the cone and signed-sum reductions are tracked separately with their checker status. The registered limiting frequency of the infinite center remains open.

Primary source: https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf
