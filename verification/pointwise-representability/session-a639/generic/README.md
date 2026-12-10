# Sun finite digit-counting API

Session: `sess-20261210-0037-a639`.

These modules supply finite counting, distinctness and actual avoidance statements for the existing Sun peeling work. They do not assert the registered conjecture, prime-order semantics or CRT reconstruction.

## Verified source

| Module | Git blob |
| --- | --- |
| `lemmas/SunDigitPeelingA639.lean` | `925148f7370baccb6462eda6c03a0ba145653bdd` |
| `lemmas/SunDigitPeelingCompositionA639.lean` | `2a8d5644bc89394222f6fc45bf3abfc38eca7f77` |

Both source versions are present in commit `2882236bd19b53a7b6a36465e176a75ef3558218`. On Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, both complete modules passed strict compilation with empty stdout/stderr, all 18 named public-theorem axiom audits, and full `leanchecker --fresh --verbose` replay. These are finite research-helper checks, not the upstream registered-problem checker.

## Importing the API

For a consumer that needs to unfold the stage definitions, use Lean 4.33's ordinary full-import facility:

```lean
module
prelude
import all lemmas.SunDigitPeelingCompositionA639

open SunDigitPeelingA639 SunDigitPeelingCompositionA639
```

The three base definitions `blocked`, `surviving` and `extensions` explicitly expose their bodies. Composition's public recurrence definitions retain their bodies behind the module interface, so plain `import` suffices for theorem applications but `import all` is needed when unfolding `ValidOn`, `ValidSchedule`, `advance`, `complete`, `factor` or `Trace`. This changes visibility only.

## One fiber and nonuniform capacities

`surviving choices rows bad` filters the choice list to exactly the values for which every listed constraint returns `false`. The exact membership equivalence is `mem_surviving`.

| Theorem | Inputs supplied by the caller | Conclusion |
| --- | --- | --- |
| `countP_le_one_of_unique` | A duplicate-free choice list; any two choices accepted by a Boolean test are equal | The test accepts at most one list position |
| `surviving_length_lower` | Each listed constraint accepts at most one choice position | At least `choices.length - rows.length` positions survive |
| `digit_survivors_bound` | Uniqueness of a forbidden digit in `List.range q` for every listed row | At least `q - rows.length` digits survive |
| `surviving_length_lower_sum` | `∀ row ∈ rows, choices.countP (bad row) ≤ cap row` | At least `choices.length - (rows.map cap).sum` positions survive |
| `survivor_exists_of_sum_lt` | The same capacities, with their sum strictly below the choice-list length | An actual listed value avoids every row |

Constraints can overlap arbitrarily and can repeat in the row list. All sums retain those repeated positions. Counts are list-position counts; use `surviving_nodup` when distinctness of values is required. No independence hypothesis occurs.

## Successive digit stages

`Stage` has these fields:

```lean
radix : Nat
budget : Nat
rows : List Nat → List Nat
bad : List Nat → Nat → Nat → Bool
```

The first argument to `rows` and `bad` is the entire current partial assignment. Every stage uses the actual digit domain `List.range stage.radix`.

The exact stage hypothesis is:

```lean
ValidOn stage parents :=
  ∀ parent ∈ parents,
    (stage.rows parent).length ≤ stage.budget ∧
    ∀ row ∈ stage.rows parent,
      ∀ x < stage.radix, ∀ y < stage.radix,
        stage.bad parent row x = true →
        stage.bad parent row y = true → x = y
```

Thus the caller proves both a row-count budget and uniqueness of the excluded digit, on each parent actually reached. Merely verifying that the numeric budget is smaller than the radix does not establish `ValidOn`.

`advance stage parents` enumerates every surviving one-digit extension, storing it as `digit :: parent`. The schedule validity is recursive:

```lean
ValidSchedule [] parents := True
ValidSchedule (stage :: rest) parents :=
  ValidOn stage parents ∧
  ValidSchedule rest (advance stage parents)
```

The second conjunct concerns the actual output of the first stage, including all of its surviving choices. Each later stage may depend on the complete preceding assignment.

## Main iteration result

`complete stages parents` runs the stages in their given list order. Since digits are prepended, output vectors store the newest digit first. `factor [] = 1` and each stage contributes `stage.radix - stage.budget` to the product.

Given `valid : ValidSchedule stages parents`, the theorem

```lean
complete_count stages parents valid
```

has conclusion

```lean
parents.length * factor stages ≤ (complete stages parents).length
```

Natural subtraction is truncated. The count theorem needs no positivity assumption; to deduce existence, additionally establish a positive initial count and a positive factor. In particular, `parents = [[]]` starts with exactly one empty assignment, and a strict budget below the radix at every stage makes every factor positive.

Two companion theorems keep the conclusion semantic:

- `complete_nodup stages parents distinct` proves distinct completed vectors from `distinct : parents.Nodup`.
- `mem_complete stages parents result` identifies membership with an initial listed parent and a `Trace`. At each stage that trace records an in-range digit and `bad parent row digit = false` for every listed row.

`advance_count`, `advance_nodup` and `mem_advance` give the corresponding single-stage statements. The lower-level `extensions_count` also supports arbitrary parent types and parent-dependent finite digit lists.

## Obligations left to an arithmetic instantiation

A consuming proof must establish the displayed capacity or uniqueness hypotheses for its actual congruence tests, prove the relevant core domain is nonempty, and connect the stored vectors to the intended residue or integer construction. The verified schedule arithmetic and these generic counting results do not supply those semantic bridges automatically.

## Receipt durability

The native passes above were actually observed. The host disconnected before its raw archive was exported, and [the reconstructed controller receipt](../local-core32/controller-receipt.json) retains that limitation explicitly. The source-bound hosted run [48448446477](https://github.com/tharunekam/math-work/actions/runs/48448446477) subsequently reproduced both complete modules, the Cartesian capacity module, and the finite numeric certificate. All four strict compiler runs and fresh kernel replays succeeded, with exactly 47 named type and approved-axiom reports.

The [complete authenticated evidence packet](../accepted-linux/README.md) now includes the original artifact ZIP, unmodified receipt, all raw command logs and source files, compiled objects, and independent archive/command audits. Its SHA256 is `1c42189ed08b83f4f4e6711a407729423666209973857950c9769702f6997a15`. The earlier lost local archive is not reconstructed or substituted for this original hosted evidence.
