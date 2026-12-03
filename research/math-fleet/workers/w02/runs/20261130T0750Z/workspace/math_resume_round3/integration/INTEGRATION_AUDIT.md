# Finite-cover integration audit

**The dispatched request and the independently generated request have the same verification key.** The only differing JSON field is the request label. Both bind one helper to the same 22 ordered declaration/guard pairs, the same immutable paths and the same committed bytes. This audit checked packaging and generated 44 axiom-print directives. It obtained zero compiler reports.

| Item | Verified identity |
|---|---|
| Owner repository | tharunekam/open-math-agents |
| Owner verifier Git blob | 30c9292859b1742cf86e683e12cffccf1b9d50cc |
| Owner verifier SHA-256 | 44fb603deb156c432687e857defd9d93b6ff441d31069a7c39a3811431177ce8 |
| Real source and guard commit | e1d585000ec33e74361d9ae5f2bd62faabd5baea |
| Commit root tree | 1d41cb87c6fb6aee09cf1db008b22b079419d3ff |
| Compiled-input candidate | 65,602 bytes with SHA-256 3e1c6e1f432e39e12b71a094adc31a8e7de33dde1405c81601f436340ce1b031 |
| Owner verification key | fe3d06f59b4a7be534727fbdbc6f9722c16a2fd91a5eefedb8ad9f38bb6ecdca |

## Immutable inputs

The common parent path is research/math-fleet/workers/w02/runs/20261130T0750Z/finite-cover/. Both entries have Git mode 100644.

| Input file | Git blob | SHA-256 |
|---|---|---|
| ColorCoverRecurrence.lean | 74627e0095b7683c0fbecb351c29a8959c2c1f34 | 07bbf17545bf6eae331db72729ef3ce0ebe75c16ae4909811fd9f7d85a54af21 |
| RecurrenceGuards.lean | e05f6d436f41aa5fb5a2a1f88e964eb1250ec7d4 | 1fba69f1f67f4fc23b11477a1445cbd0477d64029898c014b78e62963b357ae7 |

I retrieved the real commit and its complete, nonrecursive Git trees from the owner repository. I fetched both blobs through the blob-by-SHA interface. GITHUB_READS.json stores those reads, using a base64 Git-blob envelope for the decoded blob responses. It includes the 341-byte raw unsigned commit in base64. The raw commit, eight trees and two blobs each rehash to the corresponding real object ID. The source and guard independently match the reviewed SHA-256s. Replaying both the exported records and a temporary local Git database holding those same objects produced the same request bytes.

## Request and owner run

The owner verifier accepts exactly five top-level fields. They are schema_version (integer 1), request_id, purpose (kernel_helper), source_repository and helpers. A helper has exactly id, source, guard and declarations. Each file reference supplies the full lowercase 40-hex commit, canonical path, Git blob identity and SHA-256 digest. Each declaration has exactly name and guard_name. The ordered, fully qualified 22 pairs are listed in request.json. The driver emits the theorem report followed by its guard report for each pair.

The driver accepts 1–4 helpers, 1–32 declaration pairs per helper, at most 64 pairs per batch, and a request of at most 32,768 bytes. IDs have the driver's lowercase alphanumeric/hyphen syntax. Lean paths must be canonical ASCII names of at most 512 characters under workers w01–w10. They must resolve to different regular, nonexecutable files with distinct SHA-256s. Source and guard limits are 262,144 and 65,536 bytes respectively and the batch limit is 1,048,576 bytes. The driver fetches each referenced commit explicitly from the owner repository. It rechecks tree mode, both digests and input policy. The source imports mathlib modules and the guard imports no modules.

The control branch is research/math-fleet/w02. The owner verifier validates a single nonmerge, nonforced push whose immediate parent matches the event's previous head. The request commit may change only the workflow or files in the verifier directory and must touch an executable trigger to run. This integration uses a separate request-only commit after the source commit. The active w02 owner acquired generation 9 before dispatch. No remote write was made by this audit.

| Request | Label | SHA-256 |
|---|---|---|
| Generated independently in integration/request.json | w02-finite-minimum-cover-recurrence | 754674d5694033dbdf349e340d4e6c7a23be7f3d09ab16ea0a9260281ea02a36 |
| Dispatched by the owner and read back into verification/initial/request.json | w02-finite-cover-recurrence-20261130t0750z | fb7daeb81a16586ed035a2c95146c96df1efe589aa609b4fc17c65e610108764 |

The dispatched request commit is 8627850e5c7257a87c354d81b166db699a57ccf0 and its request Git blob is 1dae197d4a68b977b506ef273a033ab84dd98718. The owner parser requires exactly 44 distinct named reports for these inputs. The four anonymous definitional examples elaborate within the guard file and have no requested axiom reports. Any covered report may depend only on propext, Classical.choice and Quot.sound. The owner procedure also checks compiler status, command, timeout and pinned environment before it can record a kernel result.

## Reproduce

Run from the workspace root. To reproduce the owner-dispatched bytes, supply its request label.

    python -B math_resume_round3/integration/make_request.py \
      --github-reads math_resume_round3/integration/GITHUB_READS.json \
      --commit e1d585000ec33e74361d9ae5f2bd62faabd5baea \
      --source-path research/math-fleet/workers/w02/runs/20261130T0750Z/finite-cover/ColorCoverRecurrence.lean \
      --guard-path research/math-fleet/workers/w02/runs/20261130T0750Z/finite-cover/RecurrenceGuards.lean \
      --request-id w02-finite-cover-recurrence-20261130t0750z

For another real commit holding these exact bytes, use --repo with its local Git repository or omit this option and --github-reads to read the fixed owner repository using gh api. Both paths and the full commit are required. The generator writes JSON to standard output only after validation. The unchanged driver is included as owner_verifier.py. INTEGRATION_CHECKS.json records both positive replay paths and eight rejection checks, including changes to either input, its canonical path, a tree entry mode, and the commit object.
