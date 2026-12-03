# A401368 H1: explicit finite certificate

## Exact obligation

The admitted reduction defines H1 as follows: for every natural number `n ≤ 300`, if `2 < n`, there exist natural numbers `p` and `q` such that `p` is a twin prime, `q` is a cousin prime, and `p + q = 2 * n`. Its precise definitions are

```lean
IsTwinPrime p := Nat.Prime p ∧ (Nat.Prime (p - 2) ∨ Nat.Prime (p + 2))
IsCousinPrime q := Nat.Prime q ∧ (Nat.Prime (q - 4) ∨ Nat.Prime (q + 4))
```

All operations have their natural-number meanings. In particular, subtraction is truncated at zero. Either neighbor direction is allowed independently for each prime, and the statement requires no ordering between `p` and `q`.

The exact [reduction](https://github.com/tharunekam/open-math-agents/blob/0359fcdc807047ee0eda3b5c83418506e3ac8874/reductions/oeis-a401368.R1.lean) and [statement with definitions](https://github.com/tharunekam/open-math-agents/blob/0359fcdc807047ee0eda3b5c83418506e3ac8874/statements/oeis-a401368.lean) are preserved locally as `pinned_reduction.lean` and `pinned_statement.lean`. Their bytes agree with the frozen official checker's prerequisites, as recorded in the admission evidence.

## Complete finite argument

The assumptions imply `3 ≤ n ≤ 300`, giving exactly 298 cases. The witness certificate supplies a pair for every integer in that inclusive range. For each row it verifies primality of `p` and `q`, primality of at least one permitted neighbor for each, and the identity `p + q = 2 * n`. Exhaustion of those cases proves H1. The inputs 0, 1 and 2 satisfy no `2 < n` premise and require no witnesses.

The standalone generator uses trial division: an integer `m` is prime precisely when `m ≥ 2` and no integer from 2 through `floor(sqrt(m))` divides it. For each `n`, it tries `p` in ascending order from 0 through `2*n` and sets `q = 2*n - p`. This search is complete because any natural solution of `p + q = 2*n` has both coordinates between 0 and `2*n`. Thus the whole search needs only `p,q ≤ 600`, and all tested neighbors are at most 604. Lower neighbors use `max(0, value - distance)` to implement natural subtraction exactly.

The JSON records the first valid pair, a selected allowed prime neighbor for each coordinate, and the direction of each selected neighbor. Every row is checked again against both disjunctions and the sum identity. The chosen witnesses actually include four pairs with `p > q` and two with `q < 4`; no implicit ordering or integer-subtraction convention is used.

At the lower endpoint, `n = 3`, choose `p = q = 3`. The twin-prime condition uses the prime 5, and the cousin-prime condition uses the prime 7. Here `q - 4 = 0` in the naturals; the upper-neighbor alternative proves the condition. The sum is `3 + 3 = 6 = 2 * 3`.

At the upper endpoint, `n = 300`, choose `p = 101` and `q = 499`. The selected upper neighbors are 103 and 503, respectively. These four numbers are prime, and `101 + 499 = 600 = 2 * 300`.

## Lean proof and verification boundary

The source imports only `OMAReductions.R_oeis_a401368_R1` and declares `OMA.solution : OMA.R_oeis_a401368_R1.H1`. After introducing the hypotheses, `omega` obtains `3 ≤ n`. The proof unfolds only the two prime-predicate definitions, enumerates `n` with `interval_cases`, and supplies the 298 literal pairs. Ordinary `norm_num` discharges each closed conjunction of primality assertions, the allowed-neighbor disjunctions, and the sum equality. No additional resource options are used.

The standalone expanded guard spells out both complete predicates and the exact natural-number equation. The imported parent statement contains its existing placeholder, but neither that `main` theorem nor the reduction's `main` theorem is used by this candidate. A successful hosted compilation must still supply the exact statement guard and transitive axiom audit; importing a source file is not itself a claim that the candidate's closure passed that audit.

The unchanged original static lint has passed on these exact candidate bytes and pinned inputs. The arithmetic certificate and independent source review are separate preparation evidence. No local Lean execution was performed, and actual hosted Lean and official-checker acceptance remain pending.

## Scope and credit

Credit for the existing reduction and recorded finite assertion belongs to @dogaozden. The parent statement attributes the conjecture to Ali Ashter. This work supplies an explicit certificate for the registered finite H1 and makes no mathematical-novelty claim. H2 for `n > 300`, the unbounded parent conjecture, and repository acceptance remain separate obligations.
