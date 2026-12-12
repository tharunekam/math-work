# Actual annular numerical test and horizon assembly

Session: `sess-20261211-2239-0366`
Problem branch: `swarm/problem-Erdos1191.erdos_1191.parts.i`
Immutable dependency baseline: `f1741d46df71efeb21c63c00227de8857a11f7b3`

## Status

The three exact owned scopes are **PROVED and RELEASED** at 2026-12-12T01:13:42Z. Their repaired source at `c042eeb597076b54be2ac8880150de31b863de7d` passed all 35 strict native compilations, all independent contracts and recursive standard-only axiom audits, and all 35 separate target-module kernel replays. Root independently reran the complete offline authenticator with exit code 0. Isolation, registered H2/root, stock acceptance and upstream submission remain open.

The scope was atomically claimed and read back at `5685e0f0c66af844a56a171c7c71fd01b16d9a38`, 2026-12-12T00:40:16Z. It covers only the three new Lean files, this evidence directory, the dedicated workflow, and the corresponding shared-ledger entries.

## Accepted native receipt

Successful [run 48910279880](https://github.com/tharunekam/math-work/actions/runs/48910279880), job 150423576833, verifies the exact repaired source. The complete original artifact 16587962769 is `run-48910279880/artifact.zip`: **5,629,470 bytes**, SHA256 `a73d0b82bb5ab8e243ac82eeabc3dab12fe76a87f8c27fa79008c6e70ad21798`.

The independent validator checked all 466 ZIP members and all 465 manifest entries against the actual bytes, including the 31 unchanged dependencies, three new modules, ten original expanded contracts and 49 native objects/companions. All 109 setup/proof commands plus the separately recorded original extraction returned zero. All 265 generated and 84 original source-located axiom reports passed; every one of the ten new public theorems and ten independent contracts reports exactly `propext`, `Classical.choice` and `Quot.sound`.

| Target | Strict compile | Target kernel replay |
| --- | ---: | ---: |
| AnnularStatistics0366 | 3.518 s | 3.987 s |
| AnnularNumericalTest0366 | 4.974 s | 3.746 s |
| AnnularHorizonAssembly0366 | 3.542 s | 3.860 s |
| ExpectedTypes | 3.046 s | 3.516 s |

The complete native commands, raw stdout/stderr and resource receipts, original and generated source bytes, runtime binaries/package bindings, native objects, run/job/artifact metadata and job log are retained. This is target-module kernel replay; it does not claim a separate kernel replay of the whole Mathlib import closure. The independent review and root summary are beside the original ZIP.

Reproduce the offline authentication from this problem branch:

```bash
python3 -I verification/erdos1191/numerical-assembly/session-0366/authenticate.py --repo . --packet verification/erdos1191/numerical-assembly/session-0366/run-48910279880
```

The frozen authenticator is 45,498 bytes, SHA256 `8011c1ad76661885f89528122a49e2ff2dcb393d0857fd122350cf2e7131e9fd`. The independent review is 581,818 bytes, SHA256 `af85ed82fbf4bf3d4abfb5d133dac74aff7f019779e58332a93261c6eb7080ea`. Authentication reads and checks the recorded hosted evidence; it does not run Lean locally.

## First native attempt and exact repair

Run [48909021766](https://github.com/tharunekam/math-work/actions/runs/48909021766), job150419293259, checked source `b9e48d01c636caa4bc4a275c68e6e855f930b4ca`. The original extraction and four setup commands passed. All31 immutable dependencies, AnnularStatistics0366 and AnnularNumericalTest0366 passed their strict compiles, all254 generated and84 original axiom reports, and all33 separate target-module kernel replays.

The final assembly compile returned1 on exactly two local elaboration steps: `single_le_sum` required its explicit function parameter, and `omega` did not retain nonnegativity of a natural power when proving the positive cutoff. The repair supplies `(f := fun k => value b (4 ^ k))` and replaces that positivity tactic by `Nat.succ_pos ((4 : ℕ) ^ (7 * t))`. Every theorem statement, hypothesis, constant and all ten independent contracts remain unchanged. Revised assembly:10035B, SHA256 `e345cc5a74a85fe4e066a2b4d32f6176b400b1f7a6c089eedf62ba71ed564c14`.

Complete failed artifact16588466634 is retained under `attempts/run-48909021766/`:5411480B, SHA256 `305b7d000da2f08fe1b4ce79ea3c91eda596de8f0364ec04c385712aa693372a`. All450 archive members and449 manifest entries were checked against the actual ZIP bytes. It records104 setup/proof commands (103successful, one failed), plus the separately successful original extraction. The final assembly audit/kernel and independent-contract module were not run. Raw metadata, job log, diagnostics and actual native objects are preserved. That failed verdict is retained unchanged; the complete repaired-source run documented above subsequently passed.

## Exact mathematical result

The outer theorem keeps only original `EndpointTriangle.Consistent b` and the original eventual two-sided mean bounds

```text
∀ e ≥ J, 4^e ≤ m * value b (4^e)
∀ e ≥ J, value b (4^e) ≤ M * 4^e.
```

It derives fixed positive naturals w and U, a global cap `∀ e, value b (4^e) ≤ U * 4^e`, and a finite threshold L. For every ell≥L, use these actual sets and parameters:

| Symbol | Exact definition |
| --- | --- |
| t, h | w*ell, 8*t |
| H, D | 4^h, 2^h |
| P | (markPrefix b (4^(8*t))).filter (fun a => 4^(7*t) < a) |
| A | markPrefix b (4^(12*t)) |
| I | Ico (4^(2*t)) (4^(4*t)) |
| R z | A.filter (fun x => z*H < x ∧ x ≤ (z+1)*H) |
| mcut | 4^(7*t)+1 |
| C, B | 4268032*m^2, 100032*m^2*w |
| T, q | 25600*U*C*B^2, 512*B*C |
| s, r | h/(2*T), h/(q*U) |

The conclusion derives positive s and r, the unchanged `ProfileHorizonBridgeC022.test I P R H D D h mcut (LocalHorizonAllowanceC022.allowance D U s) 1 q U r`, at least r restricted original-gap good horizons, and at least r full good exponents. Neither a desired statistic nor the numerical test is an outer hypothesis.

All remote bins remain open on the left and closed on the right. The original prefix, consistency, marking, natural proxy, separated incidence, and horizon definitions are unchanged.

## Modules and derivation

- `lemmas/AnnularStatistics0366.lean`: seven public results. Derives annular cardinality and proxy-square caps, then the actual aligned low-mass lower bound, low second-moment upper bound, cutoff proxy bound, and remote population upper bound. The upper caps retain t=0; positive t is required only for the aligned lower-mass cancellation.
- `lemmas/AnnularNumericalTest0366.lean`: two public results. Derives E0≤28*D^2*H from the actual upper caps. Its scalar theorem derives quotient positivity, the allowance bound, and the explicit certificate 16*LHS≤11*RHS, hence strictness.
- `lemmas/AnnularHorizonAssembly0366.lean`: one public result. Extends the eventual upper mean through a finite prefix sum, uses the released l8f5 fixed-spacing remote estimate, derives every statistic, verifies the actual-bin geometry, and applies unchanged `LocalHorizonCriterionC022.local_horizons`.

Write W for the actual sum of proxy weights over P, V for the sum of their squares, cap for the proxy at mcut, N for the actual sum of remote-bin cardinalities, and Z for their squared cardinalities. The assembly obtains

```text
h*D^2 ≤ C*W^2
H ≤ B*Z
N ≤ 2*2^(12*t)
V ≤ 2*2^(10*t)
cap^2 ≤ 2^(2*t).
```

The low second-moment estimate is simply cardinality times a pointwise cap; no extra shell theorem or profile is needed. The exact bin count is 2*D−1 because H=D^2. The allowance F satisfies F^2≤25*U*D^2*(s+1), and the choice of T gives 32*B*F≤W. The numerical certificate splits the left side into its existing diagonal/short-gap, close-scale, and horizon-budget terms, bounds these respectively by one quarter, one quarter, and three sixteenths of the right side, and proves positivity of the signal before deriving strictness.

The fixed threshold used by the assembly is L=2*T+J+R0+1, where the original remote theorem supplies R0 and w>0. This ensures the late-scale, width, and quotient gates for every ell≥L.

## Verification design

The dedicated workflow `.github/workflows/e1191-numerical-assembly-0366.yml` stages the actual immutable dependency closure and the three new sources, plus independently restated full public contracts in `ExpectedTypes.lean`.

The accepted closure contains 31 unchanged dependency modules and these four new/checking modules, for 35 total. The original W96 extraction is reproduced from its pinned genuine source and original extractor. Existing source bytes and original axiom-print locations are preserved, including the ordinary public abbrev in WeightedSidonCollisionC022. The new inventory explicitly includes that public abbrev; it does not change the historical dependency or older accepted packets.

Acceptance requires all of the following actual evidence:

1. Exact source bytes, module names, imports, declaration inventories, original print locations, and expanded contracts match their bindings.
2. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, all nine package commits, and the native executable hashes match the pinned runtime.
3. Each genuine module compiles synchronously with warnings treated as errors. Every public declaration has a source-located recursive axiom audit allowing only propext, Classical.choice, and Quot.sound.
4. A separate stock `leanchecker -v` invocation actually replays each target module, with zero exit and no stderr.
5. Full commands, stdout, stderr, resource receipts, source/object hashes, native objects and companions, runtime identity, and raw run/job/artifact metadata are retained. Failed attempts are archived without rewriting their verdicts.

The local container lacks GNU `/usr/bin/time` and a complete Mathlib object cache. Source inspection and hashing are not substitutes for a native Lean verdict. The hosted gate retains its timed native commands; it is not weakened to accommodate the local environment.

## Attribution and boundary

Preserve W96/W9061606, 3727, 6b31, 4c82, e7c4, polarized-9c42, cca8, c022, 7759, l8f5, and prior authorship. The released low-annular and remote-annular packets remain unchanged; this is their next finite integration step.

The isolation exponent obstruction documented in `verification/erdos1191/low-annular/session-0366/NUMERICAL_ASSEMBLY_REVIEW.md` remains open. The chosen primary radius satisfies this finite numerical test, but the later isolation argument needs an incompatible smaller exponent using the currently available bounds. Finishing this packet does not resolve that separate obligation or authorize a registered H2/root submission.
