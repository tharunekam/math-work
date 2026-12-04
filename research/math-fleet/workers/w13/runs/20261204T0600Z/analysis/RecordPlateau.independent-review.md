# Independent review of the record plateau theorem

**PASS for all six reported results.** The exact 8,729-byte source has
SHA256 `3134e630be02fecdc2f8f97e998acf0b0fec7ae7bdf8b9addacbc435a2a3edec`.
The strict compilation receipt has SHA256
`0c90ce23bf7fe027d88226f91aa023d349e557d25306514c4b7a091c5abaf22a`.
I checked both raw output logs against the receipt and all six closure
reports against the permitted standard axioms. Compilation returned
zero at the pinned Lean, Formal Conjectures, and Mathlib versions.
[Lean source](RecordPlateau.lean) · [Receipt](RecordPlateau.receipt.json)

`score m` is \(m+\tau(m)\), and `runningMax n` includes exactly the
indices strictly below \(n\). Its value on the empty range is zero.
The first equivalence uses `sigma_zero_apply`, so the finite maximum
agrees with the inequality in the canonical problem. Ties never count
as strict records. `ConsecutiveRecords` requires both indices to be
strict records and explicitly excludes every intervening strict record.

For the three shifts 2, 4, and 6, the hypotheses `42<n` and
`360360∣n` guarantee \(k^2<n-k\) even at the largest shift. Each
\(k\mid n-k\) and \(2\tau(k)=k+2\). Pairing divisors with their
complements gives the lower bound. `Good n` supplies the matching
upper bound at each predecessor. Since \(n-6\) is included in the
maximum from argument \(n-5\) onwards, the last six maximum values
through \(n\) all equal \(n+2\). The use of strict predecessor
indices is correct at both ends.

The factorization \(360360=8\cdot9\cdot5\cdot7\cdot11\cdot13\)
has pairwise coprime components and gives \(\tau(360360)=192\).
Divisor-set containment gives \(\tau(n)\ge192\), so the jump at \(n\)
has size at least 190. In the adjacent-record equivalence the previous
record can be earlier than all three prescribed ties. The backward
direction follows because the running maximum stays equal to the first
record's score until the next record's argument. The forward direction
finds the preceding strict record attaining the positive maximum and
then uses the jump to show that \(n\) is a strict record.

The verified equivalence at the end of this source takes the explicit
wheel and threshold hypotheses. The broader elementary characterization
for all \(n\ge7\) and the unconditional record-gap estimate are
identified separately in the [record analysis](RECORD_PLATEAUS_AND_COVERAGE.md).
