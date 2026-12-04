# Hosted Lean bridges — isolated packet V5

This request retains **12 modules / 189 reports** and replaces only the Pattern
source after the actual bridge V4 failure. The other eleven exact sources compiled
in that run and contributed 165 allowed reports to its successful partial audit.
The new Pattern source still requires compilation and contributes 24 reports.
All twelve modules and all 189 reports must pass again for helper acceptance.

The historical request accounting remains 53 retained dependency reports plus
136 reports introduced after the original successful 69-report helper job. The
165/24 split describes current exact-source evidence; it does not change that
historical accounting or accept an incomplete request.

## Identity

| Field | Value |
|---|---|
| Branch | `verification/math-fleet/20261204-c3333-53e3f53c6189` |
| Prefix | `verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-bridges-v5` |
| Workflow | `.github/workflows/c3333-independent-bridges.yml` |
| Workflow name / job | `C3333 independent Lean bridges` / `helpers` |
| Audit module | `A214294IndependentHelperAudit` |
| Kind / revision | `hosted_lean_bridges` / `5` |

The existing independent-bridges workflow and concurrency group are retained.
Its eighteen exact trigger paths now point to V5. The separately prepared signed
gate request has its own workflow and group; it is outside this 12/189 inventory.
Root owns publication and launch. Earlier packets and all frozen sources remain
unchanged.

## Genuine V4 outcome

Run 47263446052, job 144808253572, head
7262075ba324965594048b333ca6dc12f2a30f4e produced the exact 55,498-byte raw receipt
SHA-256 54da1d75fb2f0567a49c8c397649695ffe464a918b3aea1ea5339c0c39c5e762.
Eleven sources compiled, including PhysicalBudget V2. Pattern V2 exited -9 after
212.98909539599998 seconds, with no compiler errors, empty stdout/stderr, and
stopped_for null. Its cgroup snapshot changed from zero to max=77, oom=1 and
oom_kill=1. This records an OOM-kill event in that command's cgroup interval; the
empty logs do not identify the theorem being checked. The driver did not record
a timeout. The subsequent 165-report partial audit succeeded while the complete
request and job correctly remained failed.

The raw receipt, readback, expected identity, run/job records, empty Pattern logs,
and artifact-integrity report are retained. The latter binds the genuine
2,538,158-byte ZIP SHA-256
39eb03e450e70e94f41c1ac5a40f98399fff273b92bf2ff453141bec429043b3, including exact
source, object and log hashes. Root archives the binary separately.

## Exact repair

Pattern V3 source SHA-256:
43edc5cc8dc98d69f7679093d7dd313c4c139394ba50c4eaec7626700a397162.
Its frozen source packet is c3333-pattern-normalization-review-v3, manifest
d0f1438755063475feb4a2eaf2897531e91a6a0cfa92364d865fd70d15346ba0.

The only executable source changes are fourteen explicit `+kernel` options on
the existing `decide` calls. Definitions, literal tables, public statements,
24 axiom-report names and fourteen diagnostic checks are unchanged. There are
no new named source helpers. The exact pinned Lean tactic implementation shows
that this mode checks the generated decision proof synchronously through a
kernel-checked auxiliary lemma, avoiding the default preliminary elaborator
reduction. It remains subject to the same transitive axiom audit. The packet
includes that pinned source and the independently reviewed exact repair diff.
No performance improvement or successful compilation is yet measured.

## Runtime and acceptance

The V4 driver is retained with exactly three textual replacements: the Pattern
source hash, revision 4 to 5, and the matching request-validation label. The shell
is byte-identical. The workflow changes only its packet prefix. Compiler commands,
source policy, pins, cgroup observations, scheduling, receipt logic, finalizer,
artifact upload and permissions are unchanged.

Pattern keeps its **900-second cap**. The same **1,320-second shared source budget**
and **180-second audit reserve** remain inside the **1,500-second absolute budget**.
No time, memory or other resource allowance is increased.

Independent modules continue after failures and blocked dependencies produce
explicit false skip rows. Partial audit results remain diagnostic. Acceptance
requires twelve exact compiled sources, full audit scope and exact inventory,
189 distinct allowed reports and verified pins. Allowed axioms remain propext,
Classical.choice and Quot.sound. Every incomplete pass stays nonzero. The unchanged
finalizer emits actual bounded receipt bytes with matching Base64, SHA-256 and
length while preserving failure and uploading available artifacts.

## Static preparation

```sh
python3 -B hosted-lean-bridges-v5/review/static_check.py --packet hosted-lean-bridges-v5 --check-manifest
```

Focused checks bind the genuine failure and partial successes, the one-source
change, exact mode substitutions, unchanged inventories, whole driver/workflow
delta, frozen manifests and all packet files. Historical runtime controls are
referenced under their original bindings and are not rerun. No Lean, solver,
network, Git write, target-state/lease change or hosted launch occurs here.

The helpers retain their stated geometric admissibility, catalog membership,
finite-bound, encoding, auxiliary-assignment and refutation obligations. This
packet supplies no complete target theorem, official acceptance or publication
intent. All corresponding scope flags remain false.
