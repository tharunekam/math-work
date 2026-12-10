# Prospective source review: registered Erdős 1052 H3

**Result: no static blocker found. Stock acceptance is still a separate required gate.** This review inspected the unchanged full candidate and its exact registered target, proof interfaces, finite tables and local publication shape. It did not start Lean, repeat a numeric certificate calculation, edit the candidate or write to a remote repository. The ongoing exact stock run belongs to `fleet_audit`; no final verdict was read or inferred for this report.

## Exact input and publication shape

| Item | Reviewed value |
|---|---|
| Candidate | `Registered.lean` |
| Bytes | 497371 |
| SHA-256 | `8e984a2af4d0084d948e0f84116ab1bfb4a1c58355e25a8b3e4fd8b9fa8b3399` |
| Git blob | `9e292f19a977978d8dc4a9fc75222d7b44f4ad1a` |
| Local checked commit | `315678bc25db214915abf4dfe85d5440c4ffdcd9` |
| Canonical parent | `679604ac18d66967a381c1e89c5b0d2c67712bf9` |
| Source cap | 524288 bytes; 26917 bytes remain |
| Final declaration | `OMA.solution` |

The local commit adds exactly one file:

```
proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3.lean
```

That path is absent from the parent commit. Its committed blob, the checked working file and `Registered.lean` are identical. The commit changes no checker, catalog or reduction file. A separate read-only hash comparison confirmed that the current check script, linter, prerequisite checkout script, staging code, statement guard, catalog and nine registered ancestors match the checked Git tree. The existing stock lint record is `ok: true`, has no errors, and identifies the expected step, imported module, theorem and target.

The candidate has exactly two imports: its registered parent reduction and `Mathlib.Tactic.NormNum.Prime`. It imports no separate research-row archive or local `PrimeCases` module. The candidate remains a complete single-file submission under the repository's source-size limit.

## Exact registered statement

The sole `OMA.solution` declaration has the imported parent reduction's exact `.H3` proposition as its explicit type. The parent is Git blob `462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a`. The candidate's `registeredMask` numeral is literally identical to the numeral used by the imported H3 definition.

H3 starts from the registered unitary-perfect-number context with exactly two repeated odd primes, its fixed small-prime divisibility conditions, bounds on the two repeated primes, the binary valuation bound, the multiple-of-32 exponent condition and the height divisibility condition. It concludes the registered survivor-mask bit and height restrictions: `s ≤ 9`, the four specified possibilities when `8 ≤ s`, and the two specified possibilities when `9 ≤ s`.

The imported H3 type is preserved throughout the final bridge. This candidate supplies H3 only; the parent reduction's H1, H2 and H4 obligations and the complete Erdős 1052 problem remain separate.

## Proof interfaces

The final proof is explicit:

```lean
theorem OMA.solution : <the imported registered H3> := by
  apply WitegRejectedCover.registered_of_rows
  apply WitegNumericInstructions.finish <;> decide +kernel
```

The supporting interfaces preserve the required obligations:

1. `WitegNumericInstructions.finish` requires two Boolean equalities, one for all ordinary rows and one for all six-hole rows. It concludes `RowsClosed` through `rows` and `assemble`.
2. `verify` pairs each base with one packed cell and requires `test && verify` recursively. Only two empty lists return true; a length mismatch returns false. The `rows` induction converts a true test into the corresponding semantic row closure.
3. `test` uses the exact packed cell, with cut `2^(cell % 128)` and instruction code `expand (cell >>> 7)`, at cutoff 53 and the specified mode. `single` passes this premise to `guarded_sound`.
4. The guarded certificate interface requires a valid configuration, positive base, cut greater than four, positive tail denominator and a complete decode to `some 0`. It uses the same initial state and depth as `searchMode`. Its soundness theorem concludes `(searchMode w e mode).unresolved = 0`.
5. `WitegSingleExceptions.necessary` proves the donor-filter coverage premise used by soundness. The final theorem does not assume that coverage premise.
6. The row-bit encoding and recovery lemmas connect every rejected eligible base to the explicit ordinary or six-hole list. `of_rows` then provides a closed search at cutoff 53, and `registered_premise_of_rows` supplies the rejected-search premise required by the registered bridge.
7. `registered_of_rejected_searches` introduces the actual H3 hypotheses. In the surviving-mask case it proves the registered mask and height restrictions. In the rejected case it constructs the genuine `Live` root and derives a contradiction through the corresponding ordinary or six-hole elimination theorem.

These are source-level interface checks. The final stock compilation must still elaborate and kernel-check the theorem bodies and every finite calculation used by this chain.

## Finite coverage

The literal source tables contain 849 ordinary bases and 73 six-hole bases. Each list has no duplicates, the lists are disjoint, and all 922 literal bases lie between 2626 and 24989 with residue one modulo four. The ordinary cells are stored in 21 chunks of 40 and one chunk of 9; the six-hole cells are stored in chunks of 40 and 33. Row and cell counts match in each mode.

The mathematical coverage argument is supplied by `ordinary_bits`, `hole_bits`, the two recovery lemmas and `covers`, followed by the registered-rank and survivor-height theorems. Counts alone are not that proof. This review checked the table shapes and literal alignment without reevaluating their certificate predicates.

The final two `decide +kernel` obligations still require every one of the exact packed-cell tests to succeed. Historical direct-row evidence, the 303-key inventory union, and the separate 65 previously verified packed positives are not used to discharge these obligations. The proposed chunking fragment in `pr-audit` has not been applied.

## Trusted assumptions and checker binding

A conservative scan using the current linter's forbidden-pattern list found no occurrence of an admission, new axiom, `native_decide`, unsafe elaboration, compiler-reduction bypass or output-injection command. The only source option names are numeric, scoped `maxHeartbeats` and `maxRecDepth`. The candidate's only directly named `Erdos1052` symbol is `IsUnitaryPerfect`.

This is a source-level finding. The completed stock check must still certify the actual transitive axioms of `OMA.solution`. Its allowed set is `propext`, `Classical.choice` and `Quot.sound`.

The current checker uses the trusted `oma_guard.lean` command. It compares `OMA.solution` to the exact imported proposition using the kernel, at a fixed guard budget of 200000 heartbeats and recursion depth 512, and requires an authenticated `OMA guard: ok` message. The candidate's local final-proof options do not alter that guard budget.

The catalog pin is Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Lean 4.33.1. The nine ancestor blobs remain unchanged from the original checking base. Current stage, imported-module build and submission deadlines are 60, 1200 and 1800 seconds. Source compatibility does not predict whether the large finite calculations fit the submission deadline or memory available to the running checker.

## Required acceptance evidence

Before describing this exact candidate as accepted, retain the completed stock run's exit-zero result and verdict for the checked commit and blob. The verdict must identify the exact file, `OMA.solution` and imported H3 target, contain no lint errors, and include the authenticated statement-guard result and final allowed-axiom report.

`source-review.json` records this review's exact identities, interface locations, critical input hashes and qualifications. It deliberately records the stock verdict as unassessed.
