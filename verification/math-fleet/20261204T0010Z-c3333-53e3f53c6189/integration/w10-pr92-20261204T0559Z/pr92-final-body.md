## Purpose

Preserve the exact Pattern diagnostics, source repairs, and actual checker evidence on the assigned `research/math-fleet/w10` branch so the next bounded proof repairs can continue from reproducible results.

## Actual results

- [Prefix V1 run 47269846582](https://github.com/tharunekam/math-work/actions/runs/47269846582): **passed**, four modules and all 65 required reports. The two copied prefixes are diagnostic evidence, not additional mathematical claims.
- [Prefix V2 run 47272520641](https://github.com/tharunekam/math-work/actions/runs/47272520641): **failed**. Prefix C passed; D and E each recorded an OOM kill. The partial audit contains 64 reports.
- [Full bridge V6 run 47274716696](https://github.com/tharunekam/math-work/actions/runs/47274716696): **failed**. Eleven modules and 165 reports passed. Pattern V4 was killed after 890.105 seconds, with one recorded OOM kill and no compiler diagnostic identifying the declaration. The complete 12-module, 191-report requirement remains unsatisfied.
- [Weighted network V1 run 47276293475](https://github.com/tharunekam/math-work/actions/runs/47276293475): **failed**. Five dependencies and 54 reports passed. The new module reports a reserved-keyword binder syntax error followed by an unknown-identifier cascade; its 11 new theorems remain unaccepted.

The original receipts, full downloaded artifacts, run/job identities, source and log hashes, successful compiler outputs, and artifact integrity reviews are archived. Final result archive commit: `0384c4ef44f12adaf40e76bf0f4a67e5869f6901`. The artifact-integrity checks passed; they do not convert either failed proof check into acceptance.

## Scope and integration

The complete Git-tree preflight covers 348 intended file paths. It preserves every current w10 blob except the intentional update of this verifier's independent-bridges workflow, adds the dedicated prefix and weighted workflows, and limits research files to this verifier's archive prefix. It preserves concurrent workers' changes. No STATE, CONTROL, publication intent, or target lease changes are included.

The complete A214294 target remains open: the physical interpretation of the exact CNF, complete kernel certificate connection, auxiliary-variable construction, and 39 other budget orbits are still required. All A214294 official acceptance and publication-ready flags remain false.

MO341854 and MO503885 retain their existing publication owner and canonical PRs #177886 and #179759. This integration does not assert either upstream PR has merged. The last included observation found both open, with neither expected proof path present on pinned canonical main `48a7311e8ad43bcadbb0c97cf4286a07153f3065`.
