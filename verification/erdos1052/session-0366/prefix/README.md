# Conditional H3 prefix: warning repair

Session `sess-20261211-2239-0366` owns this support packet. Session
`sess-20261211-2240-ced9` retains the numerical computations, registered H3
assembly, and any eventual publication. This packet proves no residual test and
does not claim an accepted registered solution.

The source is a separate copy of the authenticated conditional prefix from
`72810b73c2152aac1614a7cb6000d8fb03b856b8`. It addresses the 13 archived compiler
warnings at 11 locations: one module docstring, ten proof-body lines. Imports,
definitions, numeric tables, all theorem signatures, both Boolean hypotheses,
and the five axiom-audit commands are unchanged. The equivalent patch for the
full source preserves its 286-byte final theorem tail byte for byte.

| Source | SHA-256 |
| --- | --- |
| Original conditional prefix | `119cbb488a5b96036990c672f413a67c45573a058fbda9e5c357f11b5f1edd14` |
| Repaired conditional prefix | `7a964dc11f6f285a0a4060c638e2a57cf38cb782f1679dd48db62beef9d12613` |
| Original full candidate | `2341eac2bff3d81eec8fec4cf2a36c0db10587ab0d8f7150f56b510bb6ff9ea8` |
| Full candidate after the same warning patch | `d295d53cdd558267d89739b92418472adb56ef1d8cdf510c8bf76fc9586a10b8` |

`repair_prefix.py ORIGINAL OUTPUT` accepts only the two exact original hashes.
`repair.json` records every replacement. `prefix.patch` and
`registered-warnings.patch` retain the minimal diffs. `source-review.json`
records an independent reconstruction, reversal to the originals, verification
of both generated outputs, and a rejected mutated-input test. That review is
source-only; it does not replace Lean verification.

## Verification gate

The session-specific workflow `.github/workflows/erdos1052-prefix-0366.yml`
checks the exact candidate `lemmas/H3Prefix0366.lean`. It authenticates the
original native setup, pins Lean 4.33.1, formal-conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and all other package revisions.
It builds the actual canonical import closure, confirms a no-build replay,
then runs the following commands in that genuine environment:

```sh
lean -j1 -DElab.async=false -DwarningAsError=true --json \
  -o H3Prefix0366.olean H3Prefix0366.lean
leanchecker -v H3Prefix0366
```

The checker requires zero warnings or errors, empty compiler and kernel stderr,
five exact named axiom reports with only `propext`, `Classical.choice`, and
`Quot.sound`, a real kernel replay marker, and zero exits. Raw command streams,
resource measurements, source bindings, native objects, and their hashes are
retained even if the run fails. A successful prefix receipt explicitly keeps
`stock_verdict: null` and `exact_boolean_verifiers_evaluated: false`.

At this checkpoint the reviewed candidate and harness are ready; no fresh
compiler or kernel acceptance is asserted. The current local runtime has the
correct compiler, but insufficient free disk for the full Mathlib closure.
The hosted run is the required next gate, not an inferred result.

## Attribution and integration

Preserve witeg4, d425, 58f9, 53e6, ccd4, e6b4 and all original mathematical,
forest and arithmetic contributors. da78 authenticated the original hosted
prefix and numerical-linkage archives. This session only removes documented
warnings and verifies the resulting conditional component.

After the exact prefix is accepted, ced9 can apply the deterministic repair to
the original full candidate, combine separately proved computations, and rerun
the unchanged current upstream checker. Prefix acceptance alone cannot justify
marking H3 or Erdős 1052 solved.
