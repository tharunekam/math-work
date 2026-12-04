# Exact canonical import and final-check route

This is a separate research packet. It does not overwrite the active helper
probe, prove the claimed H2, or provide an official checker receipt.

## Prepared research request

`probe.lean` is a 772-byte import/signature/axiom probe. Its SHA-256 is
`fe5744bf557d0d98b6a9e1ffce5133939cce1118a5beb535784f41a36196b5dd`.
The unchanged local research driver accepted this request with exit status zero:

```sh
python -I verifier-w20/probe_driver.py prepare --packet verifier-w20/exact-import
```

The request uses the canonical checker commit
`f9ea568c5c40573e7a550f4486500563deba3bc2`, Formal Conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and the exact target import:

```lean
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
```

The request deliberately sets `inspect_target_inventory` to `true`. Every
recovered helper probe through run 47288721712 used `false`, so those receipts do
not establish whether direct-lint statement companion files exist.

The existing research workflow can run this packet by copying its source and
request into the worker's existing `verification/` packet. No research-driver or
official-checker change is required. The source can instead be replaced with the
assembled proof helpers and canonical wrapper, provided its first import is the
same exact module and its actual SHA-256 is recomputed in the request. Keep
`inspect_target_inventory: true` for that first canonical-import run.

## Verified local input inventory

`canonical-byte-audit.json` independently recomputes the byte length, Git blob
identity and SHA-256 of each of the 12 local canonical reduction sources. All
identities match the pinned manifest. Their combined size is 1,571,309 bytes.
The reduction import closure is complete: every imported `OMAReductions` module
is among these 12 files. The only external imports are the pinned Formal
Conjectures Erdos 1052 module and a Mathlib quadratic-reciprocity module. No local
canonical source imports an `OMAStatements` module.

The local import audit establishes completeness for compilation of these
reduction modules. It does not establish absence of statement companions named
by the official lint prerequisite helper. No such absence is asserted in the
audit JSON or in this preparation note.

The research driver's existing `canonical_inventory` resolves this remaining
inventory question from the pinned Git checkout. It runs the unmodified
`tools/proof_checkout.py --prerequisites proofs/<target>.lean`, checks every
returned path against the Git tree, and writes both existing and absent paths to
`canonical-lint-inventory.json`. It also verifies the immediate prerequisite's
expected Git blob `05d77cacddf7900a8e02bbb00710f121fd364e36`.

For this exact import the same driver configures the canonical module mapping,
runs the unmodified `oma_stage.lean` in `--git` mode, and builds the imported
module before compiling the research source. The receipt's
`canonical-staged-modules.json` audits every staged reduction and statement
against its pinned Git blob and archives those exact source bytes.

## Facts required by the canonical root wrapper

The minimal probe checks the exact H2 proposition and the signatures and axioms
of the two proved canonical facts used by `CanonicalInitialSupport.lean`:

- `ResidualRoots.window_support`, which supplies the large reserved support
  prime and its residue modulo three.
- The ancestor `unique_parent` theorem in namespace
  `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1`,
  which follows from prime multiplicity in the residual balance.

The wrapper assumes no unproved ancestor H proposition. Its local dependency
files and the two concrete certificate-root exclusions still need to compile
and integrate before the target can be called proved.

## Final official request and receipt

After the full canonical-import receipt has been recovered, replace the final
request template's `prerequisites` array with exactly the `path` and `git_blob`
pairs in the complete `canonical-lint-inventory.json` `present` array. Preserve
any additional statement paths that the official helper finds. The strict
driver requires equality of the complete direct-lint prerequisite map; the
current template's twelve reduction paths remain provisional until this
inventory is obtained.

Assemble the actual proof at the exact upstream proof path, give the theorem
the expected name `OMA.solution` and exact canonical H2 type, and compute its
real SHA-256 for `proof_sha256`. Preserve the template's exact expected lint
identity, including `type: step`, `polarity: proof`, the canonical target,
`needsReduction`, import and immediate prerequisite. Do not put a research
receipt in place of the final checker receipt.

The strict final driver executes the unmodified `tools/lint.py` and
`tools/check.sh` with `OMA_CHECK_GIT_SOURCE=1`. It accepts only an official
zero-exit accepted verdict, an exact lint identity match and a nonce-bound axiom
audit limited to `propext`, `Classical.choice` and `Quot.sound`. It checks the
trusted checker and pinned runtime identities before and after execution and
archives the proof, all staged canonical bytes, command logs and raw verdict.

Both research and final source validation currently cap the submitted source
file at 512 KiB. The research canonical import build has a 1,200-second timeout;
research compilation can request at most 1,800 seconds; the final official check
has a 3,150-second timeout. These are existing driver settings, unchanged by this
preparation.

Successful research compilation remains research evidence. Only a successful
strict final run may mark `official_checked`; neither run proves a parent Erdos
problem or establishes that a submission has merged.
