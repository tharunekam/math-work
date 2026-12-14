# Inactive Group256 verification gate

Session: `sess-20261214-0409-8738`. Atomic claim:
`8f83c5658fc8c767bd6a825dbb3789d22f36cd8c`.

**Blocked prerequisite:** current canonical lint rejects the historical Root
with `more than 300 local definitions in a reduction`. The independent current
lint receipt records that failure and passes for the six other stock stages.
Peer session `sess-20261214-0409-8f15` owns the Root compatibility repair at
`lemmas/E107Session8f15/Root.lean`. This draft keeps `enabled: false`, so the
inherited enabled-request guard prevents its execution. Before enabling, the
reviewed and verified replacement Root must be bound by immutable source bytes,
the unchanged public signature and refreshed independently reviewed manifests.
No checker restriction is relaxed and the historical Root is not edited.

This packet prepares exact checking of the four original certificate leaves for
`[256,292)`, `[292,312)`, `[312,360)`, and `[360,366)`, their original four-premise
reducer, and a separate unconditional composition for `[256,366)`. It preserves
the read-only accepted Root and Case373 Quadrant. Original proof, certificate,
type, premise and credit bytes are retained; the source manifest describes the
single-byte documentation repairs and namespace-only validation wrappers.

The reviewed Group163 gate is the immutable adaptation baseline. Sixteen helper
bodies remain byte-identical. The only helper change increases the exact bound
on introduced stock sources from six to seven; import-derived ancestry, cycle
detection, and exclusion of sibling proofs are unchanged. Four independent
original-leaf audits keep their global `OMA.solution` declarations isolated.
The combined audit imports only the closure and its four unique wrappers.

The complete required inventory is seven stock checks, twelve native source
modules, five generated audits, seventeen strict compiler/fresh-kernel pairs,
twenty-one literal type checks, thirty-seven ordered named axiom reports
(seventy-four positioned check/report messages), and forty-one wrapped raw
commands. Source caps, compiler strictness, axiom policy, sidecar binding,
runtime hashes, timeouts, action pins, runner resources and always-upload
behavior retain the reviewed controls.

The request binds canonical commit
`cbfc926c659efff8efbed5ce5b9bbbbc96d38f7a`, all ninety-eight tool files plus five
catalog inputs, and the six unchanged canonical ancestors. `upstream-drift.json`
records the difference from the older Group163 canonical pin. The driver runs
the current stock `tools/check.sh` byte for byte. It does not modify the checker.
Lean 4.33.1, formal-conjectures and Mathlib pins remain unchanged. Any eventual
upstream submission still requires a fresh check against then-current `main`.

`build_group256_gate.py` requires the immutable, read-back source checkpoint and
a local checkout of the exact canonical pin. It reconstructs the gate, checks
all twelve source contracts and fourteen bounded ancestry tests, and preserves
the exact adaptation diff and file fingerprints. It never executes the driver
main, Lean, Git mutations, or CI.

The workflow here is a draft, outside `.github/workflows`. The coordinator and
shared-branch steward must review the exact sources/gate, verify native
readbacks, and publish one explicit activation. The terminal artifact then
requires independent authentication against its actual immutable run/head IDs.
Preparation is not Lean acceptance. Other intervals, full990, the registered
target and publication are outside this gate's scope.
