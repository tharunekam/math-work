# Independent review: A401368 finite obligation H1

**Verdict: PASS for the exact mathematical statement, all 298 prime-pair certificates, complete candidate source, fully expanded guard and supplied original static-lint evidence. Actual hosted Lean compilation and its transitive-axiom report remain pending.**

The existing reduction and recorded prior finite-verification credit remain **@dogaozden**. The supplied parent statement attributes the conjecture to **Ali Ashter**. This review makes no novelty claim and does not independently certify the larger verification range mentioned in the parent comment.

## Exact scope and source identities

H1 is literally

```lean
∀ n : ℕ, n ≤ 300 →
  (2 < n → ∃ p q : ℕ, IsTwinPrime p ∧ IsCousinPrime q ∧ p + q = 2 * n)
```

The imported predicates are definitions:

```lean
IsTwinPrime p := Nat.Prime p ∧ (Nat.Prime (p - 2) ∨ Nat.Prime (p + 2))
IsCousinPrime q := Nat.Prime q ∧ (Nat.Prime (q - 4) ∨ Nat.Prime (q + 4))
```

Thus n = 3 through 300 are the 298 required cases; n = 0, 1 and 2 have false positivity premises. All variables are natural numbers, so subtraction is truncated. Both neighbor directions are allowed. The roles are distinct: p must satisfy the twin condition and q the cousin condition. There is no p ≤ q assumption, and the pair cannot generally be swapped.

The controller-authenticated admission pins the source at main `0359fcdc807047ee0eda3b5c83418506e3ac8874`, with identical source bytes at official-checker commit `e191f84ed55c2358d609a1160837cbc1397e06bd`. Local hashes and the author's pinned copies match:

| Source | Bytes | SHA-256 | Git blob |
| --- | ---: | --- | --- |
| Reduction | 799 | `94e01d0befa2bef080b14def195590adca026dfb53cf61741dc971e989d7111f` | `0d9621adf0f84ae72d91086216217e3cf0d8537c` |
| Parent statement | 1621 | `e8391563b07f4da1c5e818c504dc4cf7763c59e02b272f950ffb018106ed84bc` | `73fcdaf3b712a3ff26076813124960f2dad2ca09` |

This source pin is distinct from a subsequently assigned proof commit S. The candidate is frozen below by its exact bytes; any later S binding belongs in a separate record.

## Frozen proof and complete source check

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| `proof.lean` | 14848 | `c09a4265ff4ed9dc39c45f1d6574b30f527818a9354386fbe85b26e86a9fba49` |
| `witnesses.json` | 55303 | `1df730736f818539c1de850dcaef40f746f0656c13143b01e83195caec38cdfa` |
| `literal_guard.lean.txt` | 251 | `68ae1ec0dccd62d34b81edbe0b770e24a85910839ba5c55b2656f5a1cdd0ccc1` |

The proof Git blob is `65842044b6b04ae5b98dfe4f039916416050104d`. It imports the exact reduction, declares `OMA.solution : OMA.R_oeis_a401368_R1.H1`, introduces the original premises and derives `3 ≤ n` with `omega`. It unfolds only the two prime-predicate definitions using `simp only`, then uses `interval_cases n` and 298 ascending explicit `(p,q)` branches discharged by ordinary `norm_num`.

The whole 14848-byte file was reconstructed from the inspected header and independently checked rows. There is no additional code, resource option, native evaluator, new axiom, admitted proof or call to either imported `main` theorem. The parent statement's existing placeholder is not used by this explicit construction; the actual compiled dependency audit must still confirm the permitted axiom closure.

The literal guard spells out both full `Nat.Prime` predicates, both alternatives and the exact sum. I expanded the definitions directly from the pinned statement into H1 and compared with the guard, which ends in `_root_.OMA.solution`. Only formatting whitespace and redundant outer parentheses around the right-associative implication were normalized. No predicate, alternative, domain, bound or role changed.

## Independent primality and enumeration

The author uses trial division and ascending-p search for each n. This review independently uses an Eratosthenes sieve through 604, builds separate twin-prime and cousin-prime indicator sets, and convolves those sets to count role-labelled pairs with sum at most 600. Reconstruction selects p in descending order. There is no p ≤ q filter and no division by a symmetry factor.

The bound is complete: p and q are nonnegative and sum to `2n ≤ 600`, so each is at most 600; their upper neighbors are at most 604. The sieve explicitly marks 0 and 1 nonprime. Both lower neighbors are computed with natural truncation, and both upper-neighbor alternatives remain available. Every supplied p, q, chosen neighbor, neighbor direction and sum was checked against the independent sieve.

All 298 cases succeed. Representation counts range from 1 to 20; the first ten counts for n = 1 through 10 are `0,0,1,1,2,1,3,3,3,4`, agreeing with the supplied statement. The independent selection differs from the author's in **293 cases**.

The supplied certificates exercise all four combinations of chosen neighbor direction:

| Twin direction | Cousin direction | Cases |
| --- | --- | ---: |
| minus | minus | 76 |
| minus | plus | 98 |
| plus | minus | 82 |
| plus | plus | 42 |

The author has p > q at n = 4, 139, 217 and 218. In particular, n = 4 uses `(5,3)`; swapping this to `(3,5)` would fail the cousin condition for 5. At n = 3 and 4, q = 3 makes `q - 4 = 0`, which is not prime; the upper cousin neighbor 7 supplies the valid alternative.

The lower endpoint uses `(p,q) = (3,3)`, with prime upper neighbors 5 and 7 and sum 6. The upper endpoint uses `(101,499)`, with upper neighbors 103 and 503 and sum 600. The independent reconstruction at n = 300 instead uses `(521,79)`, with upper neighbors 523 and 83. These checks retain the exact roles and both boundaries.

The reproducible scripts and complete records are `independent_enumeration.py`, `INDEPENDENT_ENUMERATION.json`, `verify_candidate.py` and `CANDIDATE_CHECK.json`. They do not import the author's generator or execute Lean.

## Original lint and remaining gate

The original lint result reports `ok: true`, no errors and the exact canonical proof path, target, theorem, import and prerequisite. Its binding records exit 0 and this proof SHA-256. The original lint Git blob remains `914bb07844255fbc60d56444be5cb9542ddf0823`, SHA-256 `6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee`.

I inspected the complete staging-runner delta from the reviewed A275656 runner. Only the target labels, proof hash, two prerequisite blobs and corresponding descriptive text change. The original checker invocation, complete-data blob checks and sealed-memory staging are unchanged. I did not rerun lint or invoke Lean.

The next gate is actual hosted verification by the unmodified official checker against the frozen source, with exact root-qualified guard, pinned environment, successful exits and permitted transitive axioms. This review does not establish runtime, PR or merge acceptance. H2 for n > 300 and the unrestricted conjecture remain separate obligations.
