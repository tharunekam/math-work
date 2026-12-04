# Hosted Lean bridges V6

This request returns to the complete bridge inventory and requires **12 modules /
191 reports**. It retains every original 189 report requirement and adds two
explicit Pattern helper reports. Eleven exact sources remain byte-identical to
the successful source rows in bridge V5; they account for 165 reports. The repaired
Pattern source has 26 reports and remains uncompiled until the actual next run.

The historical accounting is 53 retained dependency reports plus 138 reports in
the later bridge modules. The original 136-report group gains only the two named
table-parity helpers. Diagnostic prefix reports are not included or credited here.

## Exact source repair

Pattern V4 preserves all 24 original theorem statements, definitions and literal
data. It adds these two explicitly audited helpers in the existing namespace:

- `Packing35.PatternNormalizationReview.transposeRows_parity`
- `Packing35.PatternNormalizationReview.transposeRaw_parity`

The first certifies the saved transpose array as adjacent even/odd swaps using
ordinary kernel-mode decision. The second derives the value of a table lookup.
The existing boundedness, involution and no-fixed-point proofs then use symbolic
arithmetic; the local ordering test in representatives_lower reuses the same
parity formula. No source import is added. Other proof bodies remain unchanged.

The frozen source packet is c3333-pattern-normalization-review-v4. Its source,
manifest, exact diff, provenance, static checks and independent review are bound
by this packet. The repaired source has not run in Lean. No speed, memory, or
kernel-success result is claimed in preparation.

## Actual evidence motivating the repair

Full bridge V5 run 47266297729 retained eleven successful sources and 165 allowed
reports. Full Pattern exited -9 with recorded cgroup OOM events; the complete
request remained false. Its exact receipt is 55,497 bytes, SHA-256
dfcd690e208999dbfab1e7a9196c4234c84fc09235362f90d444e978c27fe984.

Subsequent exact prefix diagnostics narrowed the failing boundary. Prefix V2 run
47272520641 at head 6aef4870d16b302016dbd51dbb19d425e656411f accepted prefix C,
which ends at transposeRaw_bounded, in about 32.830 seconds. Prefix D adds
transposeIndex_involutive and exited -9 after about 47.640 seconds. The later E
prefix also exited -9 after about 47.042 seconds. Each failed compiler command
recorded its own oom_kill increment; neither reported a driver timeout or compiler
error. A 64-report partial audit succeeded while the whole diagnostic request
correctly remained false. The empty failed-module logs do not identify a lower
level compiler operation.

That exact diagnostic receipt is 25,225 bytes, SHA-256
1fb935b2e54ef58c1c06aeab5892a6be0f512deb77eff2c0edbd4a6ea1f484f2.
Its artifact-integrity report binds the existing 1,674,342-byte ZIP SHA-256
90f91012b2eb86b10a05e61b9cff34408f4edb0e0bdf2b3d0f264f8a3dd3c300.
The raw receipts, exact run identities and integrity references are retained.
Existing binary archives are not copied into this packet.

## Identity and strict acceptance

| Field | Value |
|---|---|
| Branch | `verification/math-fleet/20261204-c3333-53e3f53c6189` |
| Prefix | `verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-bridges-v6` |
| Workflow | `.github/workflows/c3333-independent-bridges.yml` |
| Workflow name / job | `C3333 independent Lean bridges` / `helpers` |
| Audit module | `A214294IndependentHelperAudit` |
| Kind / revision | `hosted_lean_bridges` / `6` |

The workflow retains eighteen exact trigger paths. The full job authenticates
the three original worker modules by name. It does not import any diagnostic
prefix module. Earlier packets and the diagnostic/signed workflows remain frozen.

The driver is derived from exact V5 with only the repaired source hash, revision,
increased required report totals, corresponding validation labels and descriptive
receipt count updated. Compiler commands, source policy, pins, scheduler, cgroup
observations, acceptance predicates and resource controls are unchanged. The
shell is exact; the entire workflow changes only its packet prefix.

Pattern retains its **900-second cap**. The shared source budget remains **1,320
seconds**, with **180 seconds reserved for audit** inside the **1,500-second
absolute budget**. Memory limits and source-local options are unchanged. No
native or unchecked decision path is introduced.

Acceptance requires twelve exact source successes, all-module audit scope and
inventory, and **all 191 distinct allowed reports**, including every original
189 report and both new helpers. Allowed axioms remain propext, Classical.choice
and Quot.sound. Any incomplete pass remains nonzero. Partial audits remain
diagnostic. The unchanged finalizer preserves failure, emits actual bounded
receipt bytes with matching Base64/hash/length, and uploads available artifacts.

## Preparation and remaining scope

```sh
python3 -B hosted-lean-bridges-v6/review/static_check.py --packet hosted-lean-bridges-v6 --check-manifest
```

Focused checks preserve all original declarations, definitions and data; validate
the exact two-helper addition; bind the observed failures and unchanged source
successes; constrain the complete runtime/workflow delta; and verify manifests.
Historical runtime controls are not rerun. No Lean, solver, network, Git write,
target-state/lease change or hosted launch occurs during preparation.

These remain conditional research helpers. Geometric admissibility, catalog
membership, complete saved-CNF correspondence, auxiliary assignments, finite
refutations and the official target retain their existing obligations. No full
target acceptance or publication-ready claim is made. Root owns the actual launch
after independent closing review.
