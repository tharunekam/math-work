# Exact Pattern prefixes for bounded resource diagnosis

**Status: diagnostic sources prepared; neither prefix has run in Lean.** These are two prefixes of the exact frozen full Pattern V3 source, with distinct namespaces and explicit axiom-report requests. They do not establish the full 24-theorem Pattern module or any target result.

## Actual failure motivating the diagnostic

Run `47266297729`, job `144817620835`, evidence commit `330124f883bbf0a30a9616edc2c3f0b7f5d65b26` tried full source SHA256 `43edc5cc8dc98d69f7679093d7dd313c4c139394ba50c4eaec7626700a397162`. Pattern exited -9 after 53.25077604499995 seconds, with `stopped_for: null`, no compiler errors and empty stdout/stderr. Its recorded cgroup counters changed from `max=0, oom=0, oom_kill=0` to `max=58, oom=1, oom_kill=1`. The other eleven modules compiled and supplied 165 allowed-axiom reports.

The genuine recovered receipt is 55,497 bytes, SHA256 `dfcd690e208999dbfab1e7a9196c4234c84fc09235362f90d444e978c27fe984`, preserved under `reference/`. The kill is localized to the full Pattern process, not to a specific declaration. The empty progress output does not identify a completed-command boundary.

## Two exact cuts

| Source | Namespace | Last included declaration | Original byte cut / line | Reports |
| --- | --- | --- | --- | ---: |
| `PatternPrefixAReview.lean` | `Packing35.PatternPrefixAReview` | `transposeRows_size` | 19,823 bytes / line 760 | 2 |
| `PatternPrefixBReview.lean` | `Packing35.PatternPrefixBReview` | `catalogIndex_bounded` | 19,948 bytes / line 764 | 3 |

Each cut includes the existing `#check` immediately after its last theorem. Both retain the full literal catalog and transpose arrays and the intervening original definitions exactly. Both import only `PhysicalSymmetry35Review`. Each source receives one namespace-opening rename, its exact two or three `#print axioms` commands, and a matching namespace close. A common ordinary block comment identifies this diagnostic scope and marks the retained full-source header as historical provenance. It is not a module documentation command before the import.

`prefix-construction.json` records the full-source hash, byte offsets, original prefix hashes, exact namespace replacements, common comment bytes and appended suffixes. The static verifier reconstructs both files byte for byte. No edit is made to the frozen full source.

## Hosted diagnostic scope

The assembler is preparing a separate four-module request:

| Module | Requested reports |
| --- | ---: |
| `Geometry35` | 23 |
| `PhysicalSymmetry35Review` | 37 |
| `PatternPrefixAReview` | 2 |
| `PatternPrefixBReview` | 3 |
| Total | 65 |

The prefix modules are independent of each other and can both be imported by the audit. The planned per-prefix bound is 180 seconds under the existing trusted runtime and axiom gates. This source packet changes no cap and launches no job.

If A passes and B fails, the introduced catalog-index finite scan becomes the concrete next investigation boundary. If both pass, the failure lies beyond this tested prefix or needs further isolation. If A fails, the issue already lies within its smaller retained prefix. None of these diagnostic outcomes implies acceptance of the full Pattern module.

## Static check

```sh
python3 -B c3333-pattern-prefix-diagnostic-v1/verify_static.py --check-manifest
```

This checks exact construction, imports, namespace closure, theorem/report inventories, original-source preservation, proof-bypass-token absence, and actual-failure provenance. It does not invoke Lean, a solver or network access. The packet preserves no invented compiler output and claims no fresh kernel result.
