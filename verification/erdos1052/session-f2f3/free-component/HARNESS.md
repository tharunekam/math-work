# Physical free-component verification

Session: `sess-20261211-2242-f2f3`.

This harness verifies the owned physical constructor modules under `lemmas/FreeComponentF2f3/`. It uses the original complete canonical R1 source under the agreed module name `CanonicalR1`, genuine pinned FormalConjectures/Mathlib dependencies, and unchanged original forest/supplier sources. It does not run or modify the mass/normalization/application work owned by other sessions and does not report upstream stock acceptance.

## Exact setup

- Canonical repository: `lefttosolve2/open-math-agents` at `53bf711a4b57effd9b55e65033a669350c8a3fb5`.
- Canonical source: `reductions/Erdos1052.erdos_1052.R1.lean`, Git blob `10c01c7ff558c9e08596993653aaa0a764ad4189`, SHA256 `d32512613466869404a92c13482c3df7e30637e52f843218c38d5f8631c901d0`.
- FormalConjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Lean: 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Official Linux release SHA256: `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.
- Original local dependencies: pinned in `dependencies.json` to physical ownership commit `a9804490d62d844377cdb3ee610db699c5acac80`.

The hosted setup follows the working Ubuntu24.04 patterns demonstrated by cross-seed run `48897102643` and strict-prefix run `48893127142`. Those existing workflows and sources are untouched. The public Mathlib binary cache was successfully restored by these runs. The current local workspace lacks enough free disk for a fresh full Mathlib cache, so development diagnostics also run on the hosted runner.

## Launch protocol

Only a push that changes `verification/erdos1052/session-f2f3/free-component/launch.json` triggers `.github/workflows/erdos1052-free-component-f2f3.yml`. Editing sources, the driver or the workflow alone does not activate it. The root session reviews and publishes the launch; this harness preparation performs no remote mutation.

First commit the candidate sources. Then prepare a development inventory using the immutable published source commit:

```sh
python3 verification/erdos1052/session-f2f3/free-component/inventory.py \
  --source-commit FULL_COMMIT_SHA \
  --phase development --roots Component Ambient Supply \
  --output verification/erdos1052/session-f2f3/free-component/manifest.json
```

Use only ready roots for an early development run. The helper resolves the exact local import closure and hashes every selected source from Git. It prints a launch JSON object containing the source commit, phase and manifest SHA256. It deliberately does not write the triggering file.

After reviewing the manifest, save that printed object as `launch.json` and publish the launch commit. The workflow reads controls at the launch commit but separately checks out candidates at the immutable source commit. All source bytes must match the reviewed manifest.

For a final run, use `--phase final --signatures PATH_TO_REVIEWED_SIGNATURES`. All four physical roots are mandatory. The final signature source must be present beside the driver as `Signatures.lean`, contain an explicit expected-type example for every public theorem, and refer to each theorem by its fully qualified name. Its exact bytes are pinned by the manifest.

## Development and final results

Both phases compile owned modules synchronously with one worker and warnings fatal. Original canonical/dependency sources retain their inherited warning policy; diagnostics are kept rather than rewriting their comments or proof code.

Development records each independent module's result and skips a dependent module after a failed prerequisite. It can report only `DEVELOPMENT_COMPILE_PASSED_ONLY` or `DEVELOPMENT_COMPILE_FAILED`; it never claims the final gate.

The final phase additionally compiles the reviewed expected types, replays every freshly built selected module and canonical R1 using native `leanchecker`, and audits every owned public theorem/definition. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. In particular, importing the genuine FormalConjectures problem does not authorize depending on its unfinished theorem proofs: a dependency on `sorryAx` fails the named audit.

The exact FC build target is passed as a single argv entry:

```text
+FormalConjectures.ErdosProblems.«1052»:olean
```

After its build, a no-build/no-cache check verifies that the actual FC import closure is available. Canonical R1 is compiled from all its unchanged bytes. Owned sources compile in a fresh separate stage, and every produced `.olean*` object is archived with its hash. The final process can report `VERIFIED_PHYSICAL_COMPONENT_RESEARCH` only after the complete gate and an end-of-run source identity check.

## Evidence

The artifact `free-component-f2f3-RUN_ID-RUN_ATTEMPT` contains full compiler/kernel stdout and stderr, exact commands, versions, source/manifest/driver identities, copied candidate and canonical source, and the actual newly built objects. Workflow setup preserves its full cache log. An unsuccessful development run remains useful diagnostic evidence and is not a proof acceptance receipt.
