# Independent review of the lifted unit and component helpers

## Outcome

No required source fix was found. The generated unit certificate passed an
independent unmodified `drat-trim -U` check, exact original-input mapping,
decoding of the actual Lean packed data, and a separate valuation-based RUP
replay. Both Lean files remain **prepared and uncompiled**. No kernel or
official acceptance is asserted.

Reviewed `Unit446Review.lean` SHA-256:
`48d774771a7da8ae54538ae9701ae6b0f0455a4c956aab7106dbfd3445b8e3d2`.

Reviewed `Component35Review.lean` SHA-256:
`332d4c30af70bec1c18f8376c62ddf1fc79b20e7ea0917b5ff40ed604a5bee78`.

## Unit certificate and source mapping

The initial database contains exactly 1,089 referenced SW local clauses and
eight source-matched global collision clauses. Each local premise refers to an
original clause ID at most 55257. None of the nine appended assumption units
(IDs 55258 through 55266) is retained as a premise, and `[-446]` is not an
initial premise. The selected initial clauses needed no actual duplicate
literal removal.

All 45 source LRAT additions are lifted by adjoining the negations of the nine
assumptions. The exact mapping removes 64 references to the former unit
premises. Every other original hint is mapped to its corresponding concrete
database index. No lifted clause is tautological. Eight subsequent checked
resolution steps use the exact collision clauses, yielding `[-446]`.

The separately generated text DRAT contains those same 53 derived clauses and
one final empty clause. The external CNF contains the same 1,097 initial
clauses plus `[446]`. Unmodified primary-source `drat-trim -U` accepted these
exact files in 0.053 seconds. Its command and all source hashes are preserved
in `drat-check-receipt.json`.

## Actual packed Lean data

The audit reads the two table expressions directly from the emitted Lean file;
it neither executes nor imports the generator. An independent recursive
parser recovers the tree structure. Page positions are reconstructed by their
bit weights, and integer division/remainders recover every packed record.

All 1,150 clause/hint records match the independently reconstructed database.
Lengths occupy the low 16 bits; literal fields occupy 16 bits and hint fields
24 bits. Positive literal `x` is encoded as `2*x+1`, negative literal `-x` as
`2*x`. This matches `Rup35.decodeLits`: the variable remains `x`, and the Bool
polarity is true for positive and false for negative. In particular, final
record 1149 decodes to the singleton `(446, false)`.

Database and hint indices are zero-based, as required by the generic Lean
interpreter. An encoded hint zero denotes database clause zero; it is not an
LRAT terminator. Every hint is below the current derived index. Padding records
beyond the 1,150 actual records are all zero.

A separate partial-valuation implementation checks all 53 RUP steps over the
decoded tables. It requires an actual falsified clause, and it checks that
unit propagation never creates an inconsistent assignment silently. This
checks the finite data and signs independently of the generator's denied-set
implementation.

## Generic Lean proof of the unit

The strong induction has the correct range: initial indices use the explicit
premise, and each later index obtains its `validStep` fact from `scan_at` and
uses the induction hypothesis only for smaller indices. The last index is
`1097 + 53 - 1 = 1149`, which is in range. Rewriting by `lastClause` leaves
evaluation of `(446, false)`, whose true clause value states `v 446 = false`.

The emitted `checkedSteps` and `lastClause` theorems use `decide`; their actual
elaboration and kernel reduction still require a fresh Lean 4.33.1 execution.
The imported `Rup35` source was read and its decoding, range checks and
soundness theorem interfaces match the generated use. No new axiom, `sorry`,
or alternative unchecked acceptance path was introduced in these sources.

The theorem is a finite conditional implication. It does not prove that the
concrete initial clauses follow from a physical packing or establish the
catalogue semantics.

## Generic component helper

`uncovered_of_closed_small` is mathematically sound. If a packing tile meets
the region, the explicit closure hypothesis puts the entire tile inside the
region. `Finset.card_le_card` then gives `tileSize <= region.card`, contradicting
`region.card < tileSize`. Rewriting the tile cardinality and applying
`Nat.not_le_of_lt` have the correct directions.

`subset_holes_of_closed_small` correctly splits the explicit covering-or-hole
hypothesis. The covered alternative contradicts the first theorem; hence every
region cell belongs to the hole set.

`impossible_of_catalog_separator` applies the catalogue separator to the
explicitly assumed catalogue member `holes`. The preceding subset result is
exactly the inclusion that the separator excludes.

The stated hypotheses are sufficient. Packing disjointness, nonempty regions,
and tile connectivity are unnecessary for these abstract implications because
closure is already assumed. Applying them to concrete retained component cuts
still requires proving that closure, the covering-or-hole property, catalogue
membership, and the relevant separator hold. The file explicitly leaves those
obligations open.

The binder types, finset cardinality argument and theorem applications appear
consistent on static inspection. This is not a substitute for compilation and
the requested axiom audit.
