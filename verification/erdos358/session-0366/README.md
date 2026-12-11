# Verified Erdős 358 first-moment surrogate chain

**Completed and released:** `sess-20261211-2239-0366`. The four existing research modules now pass strict synchronous Lean elaboration, all 24 named public axiom audits, and four independent hosted kernel replays. The three owned surrogate scopes are complete. The disjoint collision-support scope is unaffected.

The verified source commit is `91712098f7c0b1356d815d57706fd293e7851658`, on `swarm/problem-Erdos358.erdos_358`. [Hosted run 48897078131](https://github.com/tharunekam/math-work/actions/runs/48897078131), job 150378262132, finished successfully. Its artifact 16581491339 is 505,081 bytes with SHA-256 `01c29d69078c67fc6b6aa980f522f53eb2e39cb8819de70b10cc3323709de235`.

## Mathematical scope

The package verifies the existing bounds on short blocks of consecutive odd primes, the finite length-by-length sandwich with triangular error, superquadratic growth of the prefix sum, and the explicit sublinear surrogate error:

```lean
theorem length_error_sublinear (M : ℕ) :
    ∀ᶠ x : ℕ in atTop, M * (primeLengthSum x - (blocks x).card) ≤ x
```

This is first-moment research. It does not prove the registered collision H2 or the full Erdős problem, and no new registered submission or stock-checker acceptance is asserted. Original mathematics belongs to w9061630; the existing injector repair and all earlier H1 attribution, including 6ed6's repair and the historically recorded seionwon filing, are retained. Original worker sources at `effe35af06ac2e01ac83f4a57ce2153e4d4f18fa` remain unchanged.

## Actual checked result

| Module | Public axiom audits | Strict compile, seconds | Kernel replay, seconds |
| --- | ---: | ---: | ---: |
| `PrimeBlockInjection` | 5 | 3.887675 | 6.726229 |
| `PrimeBlockUpper` | 5 | 3.497959 | 6.533638 |
| `MoserLengthSandwich` | 6 | 3.567941 | 6.519454 |
| `MoserSublinearError` | 8 | 3.686151 | 6.653140 |

All 12 recorded compile/audit/kernel commands exited 0. The compiler used `-j1 -DElab.async=false -DwarningAsError=true --json`; there were zero Lean warnings or errors. Every public report lists only `propext`, `Classical.choice`, and `Quot.sound`, or no axioms. The source has no placeholders or custom axioms. Each actual compiled object was independently replayed by `leanchecker -v` and authenticated by digest.

The runtime is Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The release archive checksum, compiler/checker binary hashes, canonical package manifest, and all nine package revisions are recorded and checked.

## Source repairs and signature preservation

Owned copies are under `lemmas/E358Surrogate0366/`. PrimeBlockInjection is byte-identical to the baseline. Upper and Sandwich needed explicit definitional normalization before arithmetic or rewriting. Sublinear needed an intended real-type annotation, whitespace around imported Matroid notation, and an explicit zero-case inequality. No definition, import, numerical constant, mathematical hypothesis, or conclusion was changed.

There is one documented public-header layout repair: baseline `maxLength_prefix` contained `0<maxLength x`, which the parser treated as Matroid `<m` notation and could not elaborate. The verified copy writes `0 < maxLength x`. Its intended type is `∀ {x : ℕ}, 0 < maxLength x → total (maxLength x) < x`. Both checkers permit only this exact header replacement; the other 26 original declaration headers are identical. The final receipt records this exception explicitly instead of describing the invalid baseline as an already elaborated signature.

Four earlier failed runs are retained under `runs/` with their original ZIPs, diagnostics, source bindings and verified prefixes. Repairs address those exact observed failures. The final successful run emitted no missing-docstring warning; no speculative docstring edit was added.

## Reproduce the offline evidence audit

From a checkout of this branch:

```sh
python3 -I verification/erdos358/session-0366/authenticate_final.py \
  --repo . \
  --run verification/erdos358/session-0366/runs/48897078131
```

This reproduces `runs/48897078131/authentication.json` without running local Lean. It verifies live-sourced run/job/artifact snapshots, the exact archive digest and 61 ZIP members, all 60 manifest entries, immutable source bytes and declaration headers, the full runtime pins, exact executed commands and working/import paths, timed-command exit evidence, generated audit source bytes, all 24 named reports and all four native object hashes. The complete ZIP is committed, so the evidence remains available after GitHub artifact expiration.

`/root/audit_swarm` independently fetched live GitHub metadata, reproduced every authenticator gate with its sole output write intercepted, compared the generated result to the saved receipt, and separately checked ZIP, command, axiom and object evidence. See `runs/48897078131/independent-review.json`. No local Lean execution is claimed; the actual strict compiles and independent kernel replays ran in the pinned hosted environment.

The high-level result is `receipt.json`; `source-bindings.json` is the original checker-input inventory. Source bytes and the successful hosted checker remain frozen at the verified source commit; this completion commit adds only evidence and ownership/documentation updates.
