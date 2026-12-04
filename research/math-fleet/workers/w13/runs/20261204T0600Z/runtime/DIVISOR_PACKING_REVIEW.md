# Independent review of divisor packing and numerical certificates

**Result: PASS for the stated internal lemmas and saved positive certificates.**

Reviewer: `/root/local_toolchain`. This review covers the final six-theorem
version of `global/DivisorPacking.lean`, including the small-divisor baseline,
and the saved sparse mass and packing diagnostics. It does not establish a
uniform packing theorem, an interval exclusion, or the full Erdős 647 target.
No established Lean source was recompiled for this review.

## Exact reviewed artifacts

| Artifact | SHA-256 |
| --- | --- |
| `global/DivisorPacking.lean` | `d80ca2b86164311a34029b9f99a3b293906032ff8fdff38c82f0c4bb246331a2` |
| `global/DivisorPacking.receipt.json` | `f5e398bf892e7b64dec861867693fc2ea96ad330515aec19aed728a4482851f2` |
| `global/DivisorPacking.stdout.log` | `bda9d155d3ed493b51e52c0b4626a4842356f09145430eefb0a72abb7f5057f9` |
| `global/mass_diagnostics.py` | `a5f88885948326e72564ef4561d15c7f5cad21553cbc3a147f47f29bafda32ba` |
| `global/mass_diagnostics.json` | `bffff631a3b688794c658b492606cbd110d56fd31488eb4866d9ef63afb17074` |
| `global/divisor_packing_diagnostics.py` | `45d5b099c10d857266a06619b129b3eb678af2c4f8bb33b4f822b27a195f2ac0` |
| `global/divisor_packing_diagnostics.json` | `c8664a9928340c2fb8d8e77e19839e0be09914b5699cc74242b3f060a7cec39e` |
| `global/baseline_packing_diagnostics.py` | `92ad44d3f455db5316e97f8a0c79abf5ca924a5ca6f9930a9ecbefea804a778b` |
| `global/baseline_packing_diagnostics.json` | `9fb8c09e26c056ddb8116d86dccec1a2325998ccbf95f4bcf4343f0bbd067a88` |
| `global/smooth_mass_endpoint_rows.json` | `1588c13f8a39b173bf616c60ad1516bce3ff601f85a5e1f600dac13f15100200` |

JSON hashes refer to the original decompressed bytes if a corresponding
`.json.gz` archive is used. The numerical audit is reproducible with:

```sh
python research/math-fleet/workers/w13/runs/20261204T0600Z/runtime/review_packing_certificates.py
```

Run from the `math-work` repository, this writes
`runtime/DIVISOR_PACKING_DATA_REVIEW.json` beside this report. The checker
accepts the compressed archives and records its own source hash.

## Formal receipt and trust scope

The source hash matches the exit-zero receipt. Its raw output exactly matches
the saved stdout log. The command uses the private FC environment, pinned
Lean 4.33.1, `-j1 -s65536`, and both strict implicit-variable options. The pins
are FC `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and Lean compiler
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

All six expected declarations have printed axiom reports. Every report uses
only `propext`, `Classical.choice`, and `Quot.sound`. There is no `sorryAx`
dependency, missing audited declaration, warning, or error in the receipt.
These are internal sufficient criteria, not an official root-proof checker
acceptance.

An earlier three-theorem source was extended while this review was in
progress. Its old receipt was not used to validate the new bytes. The author
completed a fresh check of the final six-theorem source before this review
was finalized.

## Complement pairing

For a positive predecessor `m`, suppose every member of a finite set `D`
divides `m`, is positive, and is at most `B`, with `B * B < m`. The map
`d ↦ m / d` is injective on `D`: applying `m / ·` again recovers each divisor.
The Lean proof uses divisibility and `m ≠ 0` in that cancellation step.

The image and `D` are disjoint. An overlap would give `m = x * y` for two
members at most `B`, contradicting the strict square bound. Both sets are
subsets of `m.divisors`, so their disjoint union supplies exactly `2 * D.card`
divisors. Strictness matters: a square-root divisor can be its own complement
when equality holds. The theorem does not permit that case.

## Partition across shifts

The residue-pack hypothesis assigns each `d` the positive residue
`k = n % d`, with `1 ≤ k ≤ K`. The proof indexes its fiber by `k - 1` in
`Finset.range K`. Positivity is essential because natural subtraction would
otherwise turn residue zero into index zero. It is an explicit premise and
is used when recovering `n % d = i + 1` from fiber membership.

These fibers partition `D` exactly. Within the fiber for shift `k`,
`d ∣ n - k`, and `B² < n - K ≤ n - k` supplies the strict square bound.
Each fiber can therefore be paired without overlap before the resulting
bounds are summed. The summed quantity counts incidences `(shift, divisor)`;
the proof never replaces it with an unjustified cardinality of a global
union of numerical divisor values. Distinct shifts index distinct summands.

The premises `K < n` and the strict square bound keep every represented
predecessor positive. The zero remainder is excluded, and no divisor-of-zero
convention enters the argument. For `K = 0`, the residue conditions force
`D` empty and the strict excess premise is impossible, so there is no
degenerate false certificate.

The coefficient in the final criterion is correct: the paired incidence
bound is `2 * |D| ≤ mass`; hence `K(K+5) < 4 * |D|` implies
`K(K+5) < 2 * mass`. The budget identity is
`2 * sum_{k=1}^K (k+2) = K(K+5)`.

## Small-divisor baseline extension

At each zero-based shift `i`, the extension accepts a finite set `A i` of
positive actual divisors at most `K`. The residue fiber contains only
divisors greater than `K`, so `A i` and that fiber are disjoint. The separate
premise `K ≤ B` places their entire union below `B`. Applying the already
proved complement lemma to this union prevents both seed overlap and
complement overlap, including between baseline and residue-pack divisors.

Summing gives exactly

`2 * (|D| + sum_i |A i|) ≤ mass`.

The specialization `smallDivisors n K i` is the set of every positive
divisor at most `K` of `n - (i+1)`, so its hypothesis is discharged by
membership in `Icc 1 K` and its divisibility filter. Reusing the same small
divisor at different shifts counts distinct incidences and is valid.

The numerical baseline generator correctly chooses `B = max(K, max D)`
(including when `D` is empty) and checks `B² < n - K`. These checks enforce
the strengthened theorem's `K ≤ B` premise and prevent accidentally pairing
divisors on or above a square root.

## Diagnostic extraction and independent checks

`mass_diagnostics.py` produces factorizations, divisor counts, prefix sums,
and margins at a sparse list of selected endpoints. The extraction of
explicit packs is in `divisor_packing_diagnostics.py`; the strengthened
extraction is in `baseline_packing_diagnostics.py`.

The extractor's use of a set removes repeated selected divisors. If a
selected divisor `d > K` divides `n-k` with `1 ≤ k ≤ K`, then `k < d`, so
`n % d = k`. This is the reason the explicit positive-residue validation
matches the Lean fiber statement. The extractor also validates each saved
certificate directly by integer division and strict inequalities; it does
not require trusting the factorization search that found the candidates.

The independent audit performed the following checks on the saved bytes:

- Reconstructed all 4,096 mass-table rows at the 16 original endpoints from
  their recorded prime powers, checked the prime bases with SymPy 1.14.0,
  recomputed every prefix sum and margin, and checked the summary fields.
- Checked all 24 saved large-pack certificate records, covering 12 distinct
  endpoints, by their explicit integers. It constructed the actual small
  and complementary `(shift, divisor)` sets and verified their cardinalities,
  injectivity, disjointness, and strict excess.
- Checked all 34 saved baseline certificate records, covering 17 distinct
  endpoints, including the separate smooth endpoint. It recomputed every
  small-divisor set directly by divisibility, verified the complementary
  incidences, and checked both the exact floor-count identity and the
  universal floor lower bound.
- Confirmed input/source provenance hashes and cross-checked the explicit
  lower bounds against the stored actual masses.

The positive certificate checks depend only on integer arithmetic, not
primality or completeness of the candidate factorization lists. Primality
checking is a separate consistency check for the stored actual-mass tables;
it is not a kernel proof of the numerical rows.

The saved records describe sparse endpoints. The audit does not certify
optimality of a reported first/strongest certificate, absence of other
certificates, a uniform eventual lower bound, or a full solution. The
separate all-window large-pack sweep has its own artifact and is not needed
for acceptance of any positive certificate reviewed here. No mathematical
or implementation defect was found within the stated reviewed scope.
