# Authenticated conditional Mathlib prefix

The original [run 48461993950, job 148864378947](https://github.com/tharunekam/math-work/actions/runs/48461993950/job/148864378947) successfully compiled and independently kernel-replayed the conditional Mathlib prefix. This closes the stale verification checkpoint for this component. It preserves all 13 compiler warnings and does not establish the omitted final theorem or Boolean computations.

The audit was claimed in [3ef16f4bc4863d9a37ca96e961a8aff2097577c9](https://github.com/tharunekam/math-work/commit/3ef16f4bc4863d9a37ca96e961a8aff2097577c9). No existing proof, checker or workflow was edited, no Lean process was launched, and no upstream filing was made.

## Exact inputs and reproduced transformation

The workflow/harness is pinned to `1edfdc16fc47a782cfc9a80fdf60d2b6f88ff05e`; the original three Lean inputs and transformation manifest are pinned to `4baee40c9254acf3be2b2acad5fee36bd3fe203f`.

| Original input | Git blob |
| --- | --- |
| `lemmas/numeric-primes-58f9/Registered.lean` | `9e292f19a977978d8dc4a9fc75222d7b44f4ad1a` |
| `lemmas/WitegRegisteredStart.lean` | `a65cc05dbfa12512e6a66ff37c9c9033453b9730` |
| `lemmas/WitegRegisteredBalance.lean` | `c6ac6554e2e0fe73520998f54e6bd7bde7a14ed9` |

All three original bytes were independently read and rehashed. The audit reproduces the two adapter-body replacements, checks that both theorem signatures remain unchanged, and reverses the replacements to recover the entire original file. It then reproduces the two small proof repairs and exactly 25 comparison-token spacing repairs from the checked driver. Every resulting byte matches the archived `Revised.txt` and `H3Bridge.lean`.

| Stage | SHA-256 |
| --- | --- |
| Original 497,371-byte full source | `8e984a2af4d0084d948e0f84116ab1bfb4a1c58355e25a8b3e4fd8b9fa8b3399` |
| Two-adapter derivative | `5a0756e999e364534980e1d66aa747ef00af51e20a9c833b3d95a3c5b66e9289` |
| Repaired 497,619-byte full source | `2341eac2bff3d81eec8fec4cf2a36c0db10587ab0d8f7150f56b510bb6ff9ea8` |
| Checked 497,576-byte conditional prefix | `119cbb488a5b96036990c672f413a67c45573a058fbda9e5c357f11b5f1edd14` |
| Actual archived 14,021,112-byte native object | `cc313ccf028ae6ad70d39af49b3ec1fff258cbd8b67bc0243d5ce222ff64f6e9` |

## What the five audited declarations prove

| Declaration | Verified component |
| --- | --- |
| `WitegRegisteredStart.initial_state` | The registered unitary-perfect, repeated-prime, forced-divisor and valuation hypotheses imply the prescribed sorted, distinct initial pending state and divisibility/filter properties. |
| `WitegRegisteredBalance.from_registered` | Those registered hypotheses give the required product-balance relation. |
| `WitegRegisteredLive.initial` | The registered hypotheses imply the initial `Live` state used by the numerical argument. |
| `WitegNumericInstructions.finish` | The two complete ordinary/six-hole Boolean verifications imply `RowsClosed`. |
| `WitegRejectedCover.registered_of_rows` | `RowsClosed` implies the exact imported registered H3. |

All five reported axiom sets are exactly `propext`, `Classical.choice`, and `Quot.sound`. The target is `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3`.

The 286-byte omitted tail is preserved verbatim in `raw-result/omitted-final-proof.txt`. It contains `OMA.solution`, applies `registered_of_rows` and `finish`, then attempts both final Boolean checks with `decide +kernel`. That tail was never compiled by this diagnostic. The result explicitly records `exact_boolean_verifiers_evaluated: false` and `stock_verdict: null`. The separately authenticated 65-plus-two linkage still leaves 783 ordinary and 72 six-hole tests. Full H3, uniform bounds and the root remain open.

## Original artifacts, commands and warnings

| Artifact | ID | Bytes | SHA-256 |
| --- | ---: | ---: | --- |
| Input ZIP | 16361691869 | 147,966 | `8090c38ec226a9e6498805f12eccf048438e209a9da0efe51cb3cba08c797b0d` |
| Result ZIP | 16360579911 | 4,665,657 | `b08980410ef880bbeeab5a4d5929c66af1b2775a9156107182586bd88cb3f43f` |

Both ZIPs retain their downloaded bytes. All 3 input members and 18 result members passed CRC and individual byte-hash checks. The three shared members match between the input and result ZIPs. The actual native object is retained inside the result ZIP and independently rehashed; it is not merely a reported object digest. All other result members are also preserved without byte conversion under `raw-result/`.

The compiler command was `lean -j1 --json -o H3Bridge.olean H3Bridge.lean`, exit 0 in 51.883 seconds, with 8,937,636 KiB peak RSS. The independent command was `leanchecker -v H3Bridge`, exit 0 in 18.654 seconds, with 7,072,224 KiB peak RSS and its exact replay marker. Compilation did not use `warningAsError` or an explicit synchronous-elaboration flag; this archive does not relabel it as a strict or warning-free run.

The compiler emitted zero errors, five named axiom reports and 13 style warnings: one missing module docstring, three unused tactics, seven unused simp arguments, one unnecessary sequence-focus tactic and one unreachable tactic. `warnings.json` preserves every original message, location and kind; `raw-result/compile.stdout` preserves the complete original JSON stream. The earlier 44-error diagnostic remains unchanged in its original archive and is superseded only for this repaired conditional prefix.

## Native setup and reproducibility

The original 16,890,377-byte setup ZIP is retained as its 17 exact pre-existing Git parts under `setup/`, with original metadata and reassembler. Its SHA-256 is `7743e3333508056373c8ac9806647acdbb7fc2b9bd95ea9a31d64ee00bd1d5c0`. The unchanged setup authenticator was rerun offline: all 127 payload files, 81 native records, nine genuine traces and 16 canonical inputs authenticate, including the reconstructed checked commit. Every canonical ancestor object hash reported after the full import build still matches the original archived bytes.

The hosted run used Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Its complete import closure passed the no-build check of 8,996 jobs. The subsequently warmed FormalConjectures problem object is not in the prefix artifact; its hash remains a hosted report, distinguished from the actual archived canonical objects and H3Bridge object.

```sh
python authenticate.py
```

This standalone replay reconstructs the original setup ZIP temporarily, rechecks the complete source derivation and native setup, authenticates both final artifacts and their commands, and writes `authentication.json`, `all-member-hashes.json` and `warnings.json`. It runs no Lean, network or Git operation.

## Credit and release

e6b4 retains the conditional diagnostic, integrated repair and original verification credit; ccd4 retains the adapter repairs. Preserve 58f9, witeg4, d425, 53e6 and all original source, numerical, forest and registered-reduction contributors. Session `sess-20261211-2011-da78` independently authenticated the already completed run and releases this single audit claim. The component is PROVED / RELEASED with its conditional boundary and all warnings intact.
