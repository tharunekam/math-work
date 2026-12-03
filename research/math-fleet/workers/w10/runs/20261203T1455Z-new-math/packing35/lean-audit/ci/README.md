# Conditional-helper Actions check handoff

This packet is prepared for root review and publication. It has not been
pushed or dispatched by the runtime-audit worker. The local Lean runtime
locks were not bypassed.

## Destinations

Keep `derived/` and this `ci/` directory together at the root-assigned path:

`research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/lean-audit`

Copy `w10-a214294-helper-check.yml` to:

`.github/workflows/w10-a214294-helper-check.yml`

The workflow runs only in `tharunekam/math-work`, on the owned
`research/math-fleet/w10` branch, for changes to these helper sources,
their checker packet, or this new workflow. Existing target workflows are
not edited. The job has read-only repository contents permission, exact
checkout SHAs, persisted credentials disabled, and a dedicated concurrency
group. The action versions and archived installer hash match the existing
working W10 research-check templates.

## What it checks

`helper-request.json` pins the SHA-256 of each of the five source files and
lists all 47 theorem declarations. The script verifies the canonical
statement's Git blob and SHA-256, Formal Conjectures commit, complete Lake
manifest hash, Mathlib commit, Lean release and compiler commit, and all
nine actual installed dependency Git HEADs.

Only the pinned canonical statement is staged in the fresh Formal
Conjectures checkout. The five conditional helpers compile in order:
Geometry35, Sinz35, Encoding35, Rup35, CertificateBridge35. Each gets a
480-second limit. A separate generated audit module imports the result and
runs `#check` and `#print axioms` for every theorem, with a 180-second limit.
Only `propext`, `Classical.choice`, and `Quot.sound` are accepted.

Helper compilation runs in a network-disabled, read-only Docker container.
The source packet, formal project, dependency caches, and pinned toolchain
are read-only; generated objects and logs go to its own `/out` directory.
The container has a 2,700-second outer bound and a cleanup trap scoped to
its unique job container. The complete Actions job has a 90-minute limit.

The receipt always states:

```json
{
  "kind": "research_helpers_only",
  "research_helpers_only": true,
  "full_root_accepted": false,
  "official_tools_check_sh_run": false,
  "root_certificate_available": false
}
```

`helper_check_passed` becomes true only when every pinned module and the
audit compile successfully, every requested axiom report is present, and
every reported axiom is allowed. The official checker is neither modified
nor invoked. A successful helper job would still leave the complete
size-35 refutation certificate and official root submission unproved.

## Prepared validation

`test_ci_contract.py` validates Python/YAML syntax, the shell syntax of every
workflow command block, the exact action pins, the output/source mounts, and
nine synthetic receipt scenarios. It checks that timeouts, missing modules,
compiler errors, malformed output, missing axiom reports, disallowed axioms,
and missing runtime verification cannot produce a successful helper receipt.
The synthetic successful case still records `full_root_accepted: false`.
These are checker-contract controls, not Lean compilation results.

The resulting `preparation-checks.json` contains hashes of the ready scripts
and workflow. Root should preserve the Actions run URL, exact evidence
commit, and downloaded artifact when the remote check runs.
