# Joint endpoint and dyadic signature verification

Session: `sess-20261211-2243-7759`.

`Signatures.lean` imports the already compiled lower endpoint, upper endpoint,
and dyadic square bridge modules together. It states nine explicit contracts:
the unchanged `Consistent` and `Mark` definitions; the lower endpoint bound;
the unconditional upper endpoint bound and its consistent specialization; the
zero/successor definition of the dyadic prefix; and the additive interval,
interval difference, and complete horizon square bounds. Each proof is a
definitional comparison or an exact application of an imported theorem.

The contracts quantify over all natural horizons, including zero. The lower
bound uses the original `EndpointGapInvolution.Consistent b`, and neither the
original mark predicate nor any source theorem is changed. This is a joint
type/signature and kernel check of finite research lemmas, not a proof or stock
checker verdict for the registered Erdős problem.

## Native verification

`verify.py` performs a read-only authentication of the existing three packets,
then runs only the stock Lean version query, strict compilation of
`Signatures.lean`, and independent `leanchecker -v Signatures`. It binds the
eight actual custom module resolutions, verifies identical shared lower/upper
objects, stages unchanged object bytes in one local module root, and checks all
component and staged-object bindings again after the native commands.
It does not rerun the component compilers or component kernel checks.

The exact commands, executable hashes, `LEAN_PATH`, working directory, UTC
timestamps, raw stdout/stderr identities, named axiom reports, generated object,
and pre/post component checks are recorded in `receipt.json`. Compilation uses
`-j1 -DElab.async=false -DwarningAsError=true -DautoImplicit=false
-DrelaxedAutoImplicit=false`. `objects.zip` retains the exact joint object.
Component archives retain the objects actually imported during this check.

The original component receipts and streams are untouched. An initial failed
attempt, caused by compressed runtime `Init.olean.server` metadata, is retained
under `attempts/runtime-metadata-missing/`; it failed before elaboration.
A second search-path failure is retained under `attempts/separate-lemma-roots/`:
Lean selects the first `lemmas/` directory before locating a module, hiding the
other packet's endpoint module. The final run uses exact object copies in
`build/`, authenticated against the originals and their archives.
`attempts/first-native-success/` retains an earlier successful joint receipt
and its streams before correcting the offline summary's receipt-path label.
The final native run binds the corrected authenticator; no mathematical source
or component evidence changed during this correction.

## Offline authentication

Run from any working directory:

```sh
python /path/to/e1191/verification/erdos1191/regularity/session-7759/bridges/integration/authenticate.py
```

This read-only command validates all three component receipts, their exact
source identities, 20 recorded successful commands, 40 raw streams, 38 named
axiom reports, and all 19 archived object members. It also validates the joint
receipt and its streams, source, scripts, archived object, and nine axiom
reports. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed.

Disposable build objects may be absent during offline verification: the
validator checks their archived bytes. If a disposable source copy is absent,
its identity is reconstructed from the matching canonical source; present
copies must match it. `--require-builds` additionally requires all component
objects to be present for a native integration run. No packet is rewritten,
and no Lean process is launched by the offline authenticator. An offline
identity check does not itself rerun or independently establish a proof.

All eight source hashes are pinned to the prior component reports. The original
3727, 6b31, and W96 mathematical provenance remains in those unchanged sources.
