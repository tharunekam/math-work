# Two-column extremal rigidity and sharp weighted transfer

The registered prize asks for the center column of the single black seed. The statements here apply to arbitrary two-sided Rule 30 orbits. The zero-density-bias step for the specific center column remains open.

## An optimal two-column transfer inequality

Let L and R count whites on two adjacent columns over the same N times, left column first, and put B_R=N−R. The 32-entry potential in `weighted/WeightedPair.lean` takes values from 0 to 5 on the five cells beginning at the right column. For all 128 assignments to those cells and their two neighbors it obeys

    potential(next) + black(right) ≤ potential(now) + 5 white(left).

Telescoping gives B_R ≤ 5L+5. The period-10, 155-site lattice in `weighted/WeightedSharp.lean` has temporal words 1015 and 341 in the two measured columns (bit t gives time t). Over 10m updates it gives L=m and B_R=5m. Beginning at phase 4, nine consecutive steps give L=0 and B_R=5. Therefore both constants five are individually best possible for any uniform inequality B_R ≤ aL+C, including real coefficients by dividing the period counts by m and sending m to infinity.

The 155-cell L-ring family is part of a preexisting [Rule 30 cycle catalog](https://wolframcollatzmahler.com/trove.html). The weighted inequality and its finite checks are recorded separately from the orbit's discovery. The previously documented left-to-right count bounds are in [ColumnTransfer](https://github.com/lhallee/rule30-open/blob/main/Rule30Open/Columns/ColumnTransfer.md) and [RowWhiteDensity](https://github.com/lhallee/rule30-open/blob/main/Rule30Open/Foundations/RowWhiteDensity.md).

## Every extremal time trace is forced

For the documented lower bound of 5/18 whites per cell in two columns, encode the target and four right-context bits into the state 0…63, with bit 0 on the left. Write w for the number of target whites in a state. The integer potential phi in `audits/verify_pair_extrema.py` takes values in [0,9] and the edge slack delta=phi(s)+9w−5−phi(v) is nonnegative. There are 192 distinct directed transitions, 70 of slack zero. The unique cyclic strongly connected component in the zero-slack graph has 12 states and 15 internal edges. Its phase labeling modulo nine projects to the measured pair labels

    (1, 3, 1, 3, 1, 2, 3, 1, 3).

Phase-independent rotations describe the same orbit. The left site is white once and the right site four times in each nine rows. A good edge is a zero-slack edge with both endpoints in this component. Its phase advances by one. For every edge, the supplied rank from 0…7 obeys

    1_{edge not good} ≤ 8 delta + rank(next) − rank(now).

For any trajectory, if E counts nongood edges and W=L+R, summing yields E+40N ≤ 72W+79. Thus any sequence of segments approaching the 5/18 lower bound has vanishing proportion of nongood edges and contains arbitrarily long good runs. Conversely, a true infinite orbit with the displayed two-column trace attains 5/18 exactly. Compactness of binary configurations makes the following criterion exact: the infimum over arbitrary-orbit lower white fractions equals 5/18 if and only if arbitrarily long finite segments of this displayed trace are realizable in the full rule (equivalently one orbit realizes it for all forward times). To align phases, pass to a subsequence, time-shift to the appropriate row, and pass to an initial-row limit. Projection over any finite time window depends on a finite initial interval.

Along stretches of good edges, the deviation of either individual white count from its nine-periodic prediction is at most 8/9, even for unfinished periods. Splitting at the E exceptional edges gives |9L−N|≤8(E+1) and |9R−4N|≤8(E+1).

## A periodic completion in all columns is impossible

Encode each of the nine-bit column words with the earliest time in its low bit. For left-to-right columns with temporal words (b,c), their next neighbor to the left has temporal word rotR(b) XOR (b OR c). The spatial reconstruction of (479,362), the forced measured pair, has exact preperiod 12 followed by period 135. The pair is transient.

If all columns were temporally periodic with some common period q, pass to the common multiple lcm(q,9). The spatial sequence of adjacent column pairs would be a bi-infinite path in a finite functional graph, so every pair along it would lie on a directed cycle. Spatial reconstruction starting at the forced pair remains nine-periodic and never returns to it. This excludes any finite common temporal period, including any finite spatial ring eventually realizing exact 5/18. The argument allows an aperiodic or unbounded-period right half. The earlier [PairWhiteDensity](https://github.com/lhallee/rule30-open/blob/main/Rule30Open/Foundations/PairWhiteDensity.md) notes failure of a nine-periodic completion for a minimizing cycle. Rigidity of all minimizing traces and the unrestricted-period obstruction require the additional finite graph calculation above.

## Unresolved extension and the 3/10 upper witness

A directly validated SAT witness for 181 consecutive times of the exact trace extends to 273 consecutive times by continuing its right initial row as all black. The subsequent time differs. The nine-bit pair therefore can occur in long windows. A uniform construction through every time, or a finite unrestricted obstruction, is still needed to prove or disprove sharpness of 5/18. The period-five, 15-cell witness already gives the unconditional improved upper bound 3/10. The resulting established auxiliary interval is [5/18,3/10].

The Python verifier uses only the standard library. It checks all state edges, all component phases, strong connectivity, the full spatial reconstruction to its first repeat, and the genuine local rule on every cell of both finite tori.
