# MO 489584: independent mathematical and formal interface review

## Recommendation

**PASS for the exact checked artifact.** No mathematical gap, weakened theorem, target shadowing, or unauthorized axiom dependency was found in this bounded review. The existing owner can use this review with the accepted proof and original checker receipt.

This is an independent review of the mathematical interfaces and critical closure steps, together with direct inspection of the original kernel receipt. It is not an independent recompilation or a manual rederivation of every helper in the 5,641-line proof. The official checker supplies complete kernel coverage for the exact source.

## Exact artifact

- Evidence commit: `93bd5c2f86ce80e0a8cafa18157a33dccf1e8f05`.
- Source: `research/lefttosolve/mo-489584/continuations/mo-review-20261204/inputs/proofs/mo-489584.lean`.
- Source size: 258,958 UTF8 bytes.
- Source Git blob: `626a2f95e832ec5415e23dc886b2709c1a22da69`.
- Source SHA256: `7e87f9ba618b39fbf9ae7ffb985af7da00c2fa92d1e9696ca4c7fce6d675a5c1`.
- Canonical prerequisite: `statements/mo-489584.lean`, 1,974 bytes.
- Prerequisite Git blob: `a8ebae40168d79b9e4967653916a8150b6326c22`.
- Prerequisite SHA256: `445c58dcf872bdf39f7e880dce8f3639a6d9b78fa49d82325dbb33c6c071bdb9`.

The source and prerequisite SHA256 values were independently recomputed from the exact retrieved bytes and match the checked request. [Exact proof](https://github.com/tharunekam/math-work/blob/93bd5c2f86ce80e0a8cafa18157a33dccf1e8f05/research/lefttosolve/mo-489584/continuations/mo-review-20261204/inputs/proofs/mo-489584.lean); [exact verification request](https://github.com/tharunekam/math-work/blob/93bd5c2f86ce80e0a8cafa18157a33dccf1e8f05/research/lefttosolve/mo-489584/continuations/mo-review-20261204/request.json).

## Statement, namespace, and axiom checks

After whitespace normalization, the proposition of `OMA.proof` is identical to the registered `OMA.S_mo_489584.main` proposition. It retains all four hypotheses: positivity of the coin set, the doubling bound, unbounded gaps, and existence and uniqueness of every positive amount's shortest multiset representation. The conclusion is exactly that the coin set equals the range of the natural powers of two.

The final declaration is:

```lean
theorem OMA.solution : type_of% @OMA.S_mo_489584.main := OMA.proof
```

The canonical namespace is not reopened. There is no redeclaration of `IsRep`, `UniqueSSR`, `main`, `False`, or `True`. The only active occurrence of `main` is in the final `type_of%` signature. The auxiliary `IsShortest` predicate uses the imported canonical `IsRep`.

A scan that strips nested block comments, line comments, and strings found zero active occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `run_tac`, `initialize`, `elab`, `macro`, `syntax`, or `implemented_by`. No custom meta evaluation or target-shadowing mechanism was found. Imports are the canonical statement module and Mathlib modules. The final kernel axiom report also rules out dependence on the statement file's placeholder proof.

## Mathematical seams reviewed

1. **Canonical representation and zero case.** IsShortest is defined using imported IsRep. The zero amount is handled by the empty multiset. The positive cases use the original UniqueSSR witness and uniqueness, with no extra global existence assumption.

2. **Binary-or-bounded dichotomy.** binary_or_bounded_shortest_lengths derives the dichotomy from positivity, the doubling bound, and UniqueSSR for an actual shortest-payment choice R. The bounded alternative is not an assumed unresolved helper.

3. **Bounded period profile.** bounded_payments_profile constructs its period and height from bounded shortest payments using the proved Cesaro/profile machinery. Eventual divisibility, eventual height, and absence of an all-low arithmetic progression are conclusions, not extra input hypotheses.

4. **Use of the unbounded-gap hypothesis.** height_at_least_two_of_unbounded_gaps rules out height at most one by constructing a later coin in a uniformly bounded gap. This supplies H >= 2 and hence q > 0 when H = q+1.

5. **Factorial word asymptotic.** factorial_word_asymptotic counts actual ordered words in the scaled original coin set. Its lower bound separately handles finite initial, low-rank, exceptional nondivisible-coin, and repeated-coin errors. Its upper bound uses uniqueness to bound normal-word fibers and controls nonoptimal words through first failure. No assertion that every optimizer is pure is assumed.

6. **Signed display lower bound.** eventual_signedDisplays_lower takes the proved positive-slope factorial asymptotic and supplies arbitrarily strong eventual linear lower counts with the needed order of quantified constants.

7. **Original-unit signed grid.** false_of_profile_grid uses the actual original shortest payments and original S. Scaling by p, divisibility of sufficiently large coins, and inequalities making shifted amounts nonnegative are retained in its hypotheses and construction.

8. **Protected deletion and tagged shadow.** exists_protected_deletion uses uniqueness and the protected singleton rank to force a suitable deletion; it does not assume global rank monotonicity. Tagged cubes separate distinct top faces before applying Mathlib Finset.kruskal_katona_lovasz_form. The shadow estimate is not a newly assumed axiom.

9. **Final closure.** OMA.proof passes all four original hypotheses into binary_or_profile. The binary case is the required conclusion. In the profile case, H >= 2 gives q > 0, factorial_word_asymptotic supplies the exact counting hypothesis of false_of_profile_factorial_words, and False.elim closes the original conclusion.

The review therefore found that the final proof uses the original problem's hypotheses to construct the profile and counting facts needed by the contradiction. Those facts are not introduced as additional premises of the submitted theorem.

## Direct original-receipt verification

The original [official job](https://github.com/tharunekam/math-work/actions/runs/47399804221/job/145274860787) belongs to run `47399804221`, attempt 1, at the exact evidence commit above. It completed successfully. Its preserved invocation is:

```text
cwd: /home/runner/work/math-work/math-work/checker
bash tools/check.sh proofs/mo-489584.lean /home/runner/work/math-work/math-work/results/verdict.json
exit_code: 0
elapsed_seconds: 23.394
timed_out: false
```

The 93,159-byte [original artifact](https://github.com/tharunekam/math-work/actions/runs/47399804221/artifacts/15874054041) was downloaded and decoded directly for this review. The ZIP SHA256 was independently recomputed as `9cc3f79c5aaaefa778f14b53551ee85a0a37d1bbeb41ef63e1cff166d21ca624`; the raw `verdict.json` SHA256 was independently recomputed as `87254c042f95c70c140c4a6a037b5a85db3433e1c70fd2c51bac12d013648238`.

The raw verdict has `ok: true`, `verdict: accepted`, `errors: []`, the canonical target and prerequisite, and reason `kernel accepted; axioms within propext, Classical.choice, Quot.sound`. Its final nonce and report were directly read:

```text
OMA_AUDIT_6bd9d1c9def5d530f5cbacaed9d250a5
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The checker is pinned at `99839054c29110708f13622505603148c3f1a808`. The toolchain is Lean 4.33.1, compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The [pinned driver](https://github.com/tharunekam/math-work/blob/93bd5c2f86ce80e0a8cafa18157a33dccf1e8f05/research/lefttosolve/mo-489584/continuations/mo-review-20261204/verify.py) was reviewed. It checks the exact proof and canonical prerequisite, immutable checker inputs, runtime identities, lint identity, post-check integrity, and final nonce-bound permitted axioms before reporting `official_checked`. The separate [receipt audit](https://github.com/tharunekam/math-work/blob/1a23a06f0bc8f03c24d2faa83f5cd8752b445f09/cleanup/mo489584-receipt-audit-47399804221/receipt-audit.json) already records the artifact's full manifest and before/after integrity checks; this review adds the mathematical seam and exact-statement assessment.

## Publication scope

Preserve the exact checked proof bytes. Early historical comments still describe a bounded implication as unfinished, but the later source completes that implication and defines the canonical solution. These stale comments are a nonblocking documentation issue; editing them would change the checked source hash.

Proof and publication remain with `mo-review-20261204`, preserving the preceding w05/w10 contributions and original problem attribution. This review creates no competing proof claim or submission. It does not assert an upstream merge or substitute a reviewer vote for the repository's publication process.
