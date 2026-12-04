# False step: oeis-a337036.R1.H2

## Exact claim

The canonical reduction `reductions/oeis-a337036.R1.lean` defines its second
hypothesis as

```lean
∀ m : ℕ, IsTerm m →
  (U m).card = m.divisors.card - 5 ∨
  (U m).card = m.divisors.card - 6
```

The same second conjecture is explicitly included in the source statement
`statements/oeis-a337036.lean`, which cites <https://oeis.org/A337036>.

## Counterexample and provenance

Use the counterexample already supplied by **@renatocastro33** in canonical
`proofs/oeis-a337036.lean`, at upstream commit
`f821b6aec5d23c700cd82c18e23908f4a8f1167e`:

\[
m=54101\cdot56503\cdot69709=213091267388327.
\]

The three factors are distinct primes. Its eight positive divisors, in order,
are

```
1, 54101, 56503, 69709, 3056868803, 3771326609,
3938767627, 213091267388327.
```

The six ordered divisor quadruples satisfying `x^3+y^3+z^3=w^3` are exactly
the six permutations of `(1,54101,56503)` followed by `69709`. In particular,

\[
1+54101^3+56503^3=69709^3.
\]

Thus `U m = {1,54101,56503,69709}`. This is a nonempty proper initial segment
of the divisors, so `IsTerm m` holds. However, `U m` has **4** elements while
the divisors have **8** elements. The alleged alternatives are **3** and **2**,
and both fail.

The attached Lean source reuses the credited canonical membership and bound
lemmas, then adds exact cardinality calculations and refutes the precise
registered hypothesis. Independent complete integer enumeration is recorded
in `evidence/arithmetic-validation.json`.

## Existing root outcome

The root conjunction was already refuted by the canonical proof using its
first conjecture, namely divisibility by 144. This report concerns the
distinct, still-listed second hypothesis. It does **not** claim a new root
closure or a newly discovered numerical counterexample.

## Checker status and requested disposition

The unmodified pinned official lint recognizes the exact target and disproof
polarity, but rejects the submission category with:

> step disproof submissions are not enabled yet; file a false-step review report

That raw result is preserved in `evidence/lint.json`. Consequently this packet
is **not official_checked**, the Lean draft has not received an official
compiler receipt, and it is **not publisher-ready as a proof PR**. No checker
rule was changed or bypassed. The appropriate disposition is a false-step
review of `oeis-a337036.R1.H2`, using the exact evidence above.

## Files

- `proofs/oeis-a337036.R1.H2.lean`: complete exact Lean disproof draft.
- `canonical-inputs/`: immutable statement, reduction, and credited canonical
  counterexample source used to construct this packet.
- `evidence/provenance.json`: source attribution and hashes.
- `evidence/arithmetic-validation.json`: independent exact enumeration.
- `evidence/lint.json`: unchanged official static-lint rejection.
- `progress.json`: explicit unchecked status and scope.
