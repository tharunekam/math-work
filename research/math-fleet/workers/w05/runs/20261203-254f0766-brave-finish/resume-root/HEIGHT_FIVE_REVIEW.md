# Root review of the height-five corridor

Reviewed on 3 December 2026 after the independent replay of the tightened
stage reserves. The paper is `../resume-departure/HEIGHT_FIVE_CORRIDOR.md`.
The exact corridor input hash is
`af2feee001fa138fb0e4e7cfc4eb610ef52b31d7737dbb1867c21a74d401c631`;
the independent replay is `../audit/height5-tight-independent-replay.json`.
This review does not confer Lean or official root acceptance.

The residual alphabet includes repeated copies of B. In an all-binary
optimum at an amount at least B, carrying lower repetitions forces a B
copy, which can be selected as the center. Thus the bin argument includes
every all-binary and arbitrary-phase case. A fractional optimum retains
all entries at least B, and the four possible added aligned powers total
at most 15Q. Its dimension change pays for a drop to heights three or four
at precisely the dimensions used in the backward room recurrence.

Protected four-bit masks are checked one augmentation at a time against
the independently established lower-height rooms. Every actual center is
at most the last tested total, so charging the stage reserve after the
entire window safely includes every protected-mask total. A competing
mask with no more terms contradicts uniqueness even if its own payment
has not separately been shown optimal. Distinct centers imply distinct
payments because the larger center exceeds every residual bit.

Each bin capacity counts all possible center coordinates, including those
before the start. Within-bin pairs consume at most twice each remaining
positive difference, globally. The integer price inequality is valid for
every possible occupancy; an optimum price is not required for validity.
The independent implementation reconstructs the event-bin maxima and
prohibited differences by different methods and confirms all 23 gates.

The fingerprint tail uses a shift of signed weight nine, so residuals of
at most four coins cannot differ by that shift. Its alphabet includes the
possible carries into 2B and 4B. The exact polynomial tail and the lower
height terminal reserve agree with the independently unrolled recurrence.
The sufficient room at dimension 15 is `15702853/16384000 < 1` and only
decreases at larger dimensions.

For odd normalized offset 19093, the five digits of 107 and the four digits
of 19200 give the stated failed payment. The preceding four augmentations
are protected and supply the exact rank-step hypotheses. The available
room is `1+(19093-107)/2^s > 1`; hence the witness lifts to every possible
larger dimension, as independently verified. Together with the prior
rank-four catalog this excludes every odd normalized offset below 21139.
No admissibility is claimed at or above that bound, and the general root
remains open. No concrete gap was found in this reviewed argument.
