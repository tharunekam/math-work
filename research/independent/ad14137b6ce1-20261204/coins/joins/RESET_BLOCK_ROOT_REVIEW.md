# Independent review of the reset-block counting formula

The paper derivation in ../algebra/RESET_BLOCK_CROSSINGS.md is consistent
with the already checked lexicographic count semantics. The new numerical
implementation is not itself a Lean certificate.

At a tie, the V-plus-negative candidate has the smaller second score, so
the continuation orbit uses p(k)=ceil((d−a)k/d), with the endpoint convention
stated in the note. Subtracting the endpoint indicator from the positive
count makes every nonempty reset block independent of its preceding reset.
An A-ending block with positive count i has length 1+floor(di/(d−a)); a
B-ending block with negative count n has length ceil(dn/a). Immediate
resets remain separate length-one tokens. This also handles a=d−a=1.

Subtracting the two endpoint equations gives F_B−F_A=(x−1)/(1−z).
The trailing-run identity (1−z)T=xz+(x−1)A then gives
(1−z)(1−H)F_A=1+(x−1)H. Thus the stated expression
F_A=(1−x)/(1−z)+x/((1−z)(1−H)) follows. At an upward level-m crossing,
the positive count exceeds one, so the correction term has no coefficient.

The centered-width shifts are also exact at ties. For a positive token the
shift is one precisely when the earlier positive residue is no larger than
the new residue. For a negative token it is one precisely when the earlier
negative residue is strictly smaller. Both shifts are nonnegative, so
discarding coefficients above the largest requested excess cannot affect
a requested coefficient. The union of lower-left target rectangles is
closed under every recurrence dependency.

The packed implementation's proof obligations are explicit: fixed-width
fields must not carry into adjacent coefficients, residue-prefix queries
must implement the displayed sums, and doubling shifts must compute the
truncated prefix convolution. Positivity makes intermediate partial sums
no larger than the corresponding complete recurrence coefficient. These
conditions are mathematically justified in the note but still need their
complete formal evaluation interface.

The author's exact replay matches all 868 selected middle cells, and a
separate replay matches the 62 selected smaller cells. The root audit uses
neither reset-state transitions nor the packed implementation. It enumerates
every ternary signed expansion through the possible leading carry, chooses
the exact lexicographic optimum for each represented integer, and compares
the full sign-count distribution with an ordinary three-dimensional scalar
series recurrence. All 711 complete distributions through width eight and
denominator sixteen agree. This independently checks the endpoint correction,
the integer tie conventions and the complete generating-function identity.

The root source and immutable input hashes are recorded in
crossing-block-series-root-audit.json. Timings of the Python replays do not
establish the running time of a Lean kernel certificate.
