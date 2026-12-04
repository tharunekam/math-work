# Dedicated signed gate-assembly Lean request

This isolated request checks **5 modules / 54 reports**: Geometry35 (23), Sinz35
(7), Encoding35 (7), CounterGates35Review (6), and SignedGateAssembly35Review (11).
The four exact dependency sources and their 43 reports were checked in the actual
bridge V3 partial audit. The new eleven-report source is frozen and independently
reviewed but remains uncompiled. All five sources and all 54 reports must pass
again in this job.

## Independent launch identity

| Field | Value |
|---|---|
| Branch | `verification/math-fleet/20261204-c3333-53e3f53c6189` |
| Packet prefix | `verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-signed-gates-v1` |
| Workflow path | `.github/workflows/c3333-signed-gates.yml` |
| Workflow name | `C3333 signed gate assembly` |
| Job | `helpers` |
| Concurrency group | `c3333-signed-gates-53e3f53c6189` |
| Audit module | `A214294IndependentHelperAudit` |
| Kind / revision | `hosted_signed_gate_assembly` / `1` |

The workflow has eleven exact trigger paths: itself, the driver, shell, request,
five source files, and two pinned reference files. It has a distinct workflow and
concurrency group from the 12-module/189-report bridge run. Preparing or publishing
this new packet does not alter that run or its frozen inputs. Root owns launch.

## Scope

The new source proves signed literal, clause and CNF substitution, instantiated
half/full-adder relations, local gate arithmetic, and conjunction assembly for a
finite gate list. Arbitrary aliases and complemented inputs are allowed; there
is no injectivity hypothesis. A concrete saved full-adder gate with inputs
[-3125,-3124,-3124] and outputs 9409/9410 retains all fourteen actual clauses,
including repeated and tautological rows. Its output relation and arithmetic
identity are proved from the exact substituted schema.

The frozen source packet is c3333-signed-gate-assembly-review, manifest SHA-256
3803ec34272fdc7500ed983cd6228b1b39faf062eaf2d8ee2de5e61a41461530. New source SHA-256:
0ca2fd74c7481a1b44dbc01059a00d81d94821e7ba9aa236bd6cace7e8d0adcc.
This is a local assembly layer. Weighted telescoping, fresh auxiliary extension,
binary output uniqueness, the full saved 1,054-gate clause identity, physical
boundary predicates, finite refutations, and the official target remain separate.

## Genuine checked dependency evidence

Bridge V3 run 47259166210 produced the exact 52,274-byte receipt SHA-256
5236ce8a615969b250b2f9b3d5ceae00e07fcb3c67e632855076267fa8ca01d2. Its complete request
failed later, but the four dependency modules selected here compiled and all 43
of their declarations occurred in its successful 149-report partial audit with
allowed axioms only. The raw receipt and artifact-integrity report are retained.
The static checker verifies these exact source/report bindings and preserves the
prior whole-request failure status. No prior receipt accepts the new source.

## Runtime and strict acceptance

The driver is derived from sealed hosted-lean-bridges-v4. Changes are limited to
module hashes/imports/resource entries, kind/revision/count constants, two request
error labels, and the descriptive limitations list in the receipt. Process control,
compiler flags, pin validation, source policy, scheduling, partial audit handling,
receipt acceptance, and optional bounded cgroup observations are unchanged. The
shell and fail-closed receipt finalizer are byte-identical.

The three original worker sources are authenticated by name. The fixed Lean,
formal, Mathlib, canonical statement and archive pins are unchanged. Compilation
uses the existing 1,500-second absolute budget, with 1,320 seconds for sources and
180 seconds reserved for audit. Per-module caps are 480/480/480/120/300 seconds
inside that shared window. No additional time is granted by adding the caps.

Acceptance requires all five exact source successes, full audit scope and exact
inventory, all 54 distinct reports, verified pins, and only propext,
Classical.choice and Quot.sound. A failed source or incomplete audit remains a
nonzero failure; partial reports are diagnostic only. Missing receipt/runtime
paths fail closed. The finalizer emits actual bounded receipt bytes with matching
Base64, SHA-256 and length, preserves failure, and uploads available artifacts.

## Offline review

```sh
python3 -B hosted-lean-signed-gates-v1/review/static_check.py --packet hosted-lean-signed-gates-v1 --check-manifest
```

Checks cover the exact dependency closure, 54-report inventory, frozen source
copies, genuine dependency receipt, entire permitted driver delta, dedicated
workflow identity, unchanged finalizer, and manifests. Existing runtime controls
are reused under their original bindings without rerunning them. Independent
closing review follows sealing. No Lean, solver, network, Git write, target state,
lease mutation, or launch occurs during preparation. Official/full-target and
publication-ready claims remain false.
