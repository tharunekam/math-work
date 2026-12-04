# Checkpoint 8: exact remaining covers and local feasibility

The original JSP-000550 / Erdős 677 conjecture remains open. This checkpoint
preserves the completed length-five coefficient cases 4/3 and 3 from earlier
checkpoints. It does not add a completed coefficient case or a Lean theorem.
All 27 existing kernel-checked Lean research sources remain unchanged.

## Ratio two

The normalized halves of true rational directions lie in the matching-field
part of the elliptic Kummer group. The producer's diagonal-cover construction
and exact loop calculation give nine geometric pullbacks, with zero Steinberg
projection. Undoing the matching correspondence gives even-cardinality cycles
on the outer six-vertex graph. The outer incidence torsor is geometrically
constant; its value at the rational base fixes the arithmetic constant to zero.
This is the specific geometric input to the new matching descent. It is a
mathematical argument, not a Lean formalization or a full elliptic-rank bound.

The complete matching-field S-squareclass space has dimension 29 and its
rational norm kernel dimension 24. Exact finite-place Kummer images and real
signs leave dimensions 5 and 7 for the two twists. The outer incidence norm and
orientation conditions leave dimensions 4 and 6, hence 16 and 64 masks. The
correct good-prime filters reduce these to **8 and 48**, respectively.

The primary agent reran the global inputs within the finite-place computation,
all 38 finite-place checks, the real restrictions, outer transfer and exact
norm orientation, both finite-field data generators, and the final mask sieve.
The independent PARI implementation of all 62 degree-one elliptic groups gives
the same result. A separate standard-library finite-field implementation
rebuilds all 90 higher-residue tables. A third chord/Euler-character check
rebuilds the degree-one groups and passes 422 applicable known-direction
controls. The exact overlapping solution at centers 7 and 8 is checked over
43 rational primes and 83 marked primes, including all three tested places
over 7 where its direction is infinity.

### Correction recorded before publication

An exploratory version of the primary Python filter reported 4 and 32 masks.
It tested membership in a mutable square-root dictionary after nonsquare
lookups had inserted empty entries. The known overlap exposed this error.
The corrected implementation tests the actual square-root set and uses
nonmutating lookups. All counts in this checkpoint use the corrected code.
The earlier counts 4 and 32, and their mere execution replays, are superseded.
Those counts were not part of the previously published checkpoint 7, and the
completed coefficient-three proof does not depend on this filter.

The matching GP transcripts contain one nondeterministic wall-clock line,
`Start relative discriminant <getwalltime()>`. The root receipts retain the
raw outputs, require exactly that one metadata line, and compare every other
byte. They claim mathematical-transcript identity, not raw byte identity.

The surviving covers are not classified. In particular, the known overlap
prevents a pure finite-congruence contradiction for the full twist-seven set.
The active twist-four route uses its rational genus-two Jacobian directly;
its unfinished calculations are outside this frozen packet.

## Coefficient four

The rational genus-two Jacobian has certified rank five. Its dyadic quotient
and the full 64-element 2-primary specialization at three have been computed.
The combined restrictions retain 56 coefficient vectors modulo four. The
zero-product pair of centers (1,2) satisfies the homogeneous product equation
and the corresponding clipped small-prime defect restrictions, while lying
outside the required domain of positive five-term blocks. Its survival shows
why these finite restrictions alone cannot finish the original integral case.
The global rank and both local arithmetic packets were rerun successfully.

## Coefficient twelve

The rational genus-two Jacobian has certified rank six and trivial torsion.
Five finite point classes and the infinity difference generate modulo two.
Sixty independently enumerated finite-field character rows prove saturation
at every odd prime through 31. Good-reduction point counts at 7,17,19 give
orders 143,483,592, proving trivial rational torsion. Thus the six coefficients
may legitimately be used modulo the powers occurring in the mixed sieve;
the rank-six certificate alone would not justify its odd-modulus conditions.

The original LCM conditions leave root masks 29 and 117. The packet contains
the full dyadic quotient modulo 32, ternary formal data modulo 27, complete
specializations at 11,13,71,401, and 22 good-prime projections. The two rows
below satisfy all of these simultaneously, including coupled coordinates
that come from one permissible signed local point at each bad prime.

| Mask | Coefficient vector modulo 1,606,651,200 |
| --- | --- |
| 29 | (1221055735, 427763579, 424, 2899, 1491895395, 1224117845) |
| 117 | (289198967, 1073218712, 1224, 918088363, 459046324, 1147608219) |

These are residue vectors of divisor coefficients. They do not assert the
existence of global points satisfying the center equation, integer centers,
or LCM collisions. They prove that the recorded combined local conditions
do not exclude either mask. The root replay independently reran the exact
arithmetic and the CRT-witness verification, including the required global
odd-saturation and torsion evidence.

The degree-15 pair-field curve for mask 29 has a known rank-two subgroup.
Exhaustion at all 15 embeddings over 337 classifies its entire saturation:
there are only four signed points, at slopes -34/21 and 38/27, neither giving
integer centers. The root replay checks the algebraic setup, all 425,984 signed
tuples and their binding to the exact controls. A full elliptic rank upper
bound of two is still missing. Mask 117 has no known base point in this
packet. The stored search through 30,492,605 sparse presentations is bounded
discovery data only and was not rerun by the primary agent. It is not a proof
that the curve has no point.

## Review level and continuation

The finite calculations have actual exit-zero receipts, empty error streams,
frozen source hashes and comparisons with the stated outputs. The geometric
and local-model arguments are mathematical proofs at the stated auxiliary
scope. None of them is an end-to-end Lean proof of the original conjecture.

Research continues in three disjoint subtasks of this same original claim:
the ratio-two twist-four global Jacobian, the coefficient-twelve arithmetic
obstruction, and an all-length structural audit. The all-length audit's new
drafts are not included as established results in this checkpoint. No second
original problem is claimed, and no Justin submission, acceptance, prize,
or upstream solution merge is recorded.
