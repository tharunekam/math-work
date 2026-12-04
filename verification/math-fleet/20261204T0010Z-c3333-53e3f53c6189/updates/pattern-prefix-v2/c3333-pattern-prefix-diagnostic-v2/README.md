# Exact Pattern prefix diagnostic V2

**Status: uncompiled diagnostic sources.** This packet continues the successful A/B experiment with three later exact prefixes of the unchanged full Pattern V3 source. It introduces no proof rewrite, new reduction mode, runtime-cap increase, or full Pattern acceptance claim.

## Actual positive baseline

Run `47269846582` at evidence commit `58877c124ac7f988ddb6cdc8f1cef08e582b87f7` completed successfully: all four modules and 65 reports passed. Its genuine recovered receipt is 22,908 bytes, SHA256 `c39f87a19ca1893f76789a2fc5d1d8597dacb1377cd4b8ae4204a0e6590738c7`.

| Prefix | Last theorem | Observed elapsed seconds | Memory-event change |
| --- | --- | ---: | --- |
| A | `transposeRows_size` | 4.604992433000007 | All recorded counters stayed zero |
| B | `catalogIndex_bounded` | 20.218948413999982 | All recorded counters stayed zero |

The receipt records cgroup events, not peak RSS or a peak-byte measurement. In particular, these observations establish successful execution of the first catalog-index scan; they do not establish its maximum memory use or acceptance of later declarations. The separate conditional List.all preparation remains unused.

Full V3 previously failed in run `47266297729` after 53.25077604499995 seconds with an OOM-kill counter increment. Its source remains SHA256 `43edc5cc8dc98d69f7679093d7dd313c4c139394ba50c4eaec7626700a397162`. Both the actual full failure and successful-prefix receipts are preserved as references.

## Next boundaries

| Prefix | Last included theorem | Original byte cut / line | Reports |
| --- | --- | --- | ---: |
| C | `transposeRaw_bounded` | 20,073 bytes / line 768 | 4 |
| D | `transposeIndex_involutive` | 20,333 bytes / line 776 | 5 |
| E | `normalizeIndex_mem` | 25,001 bytes / line 873 | 9 |

C adds the next array bound to the already accepted B prefix. D additionally introduces `transposeIndex` and its involution theorem. E additionally includes absence of fixed transpose indices, the representative list and cardinality proof, lower-index characterization, and normalization membership. These boundaries isolate the next bound and the first nested transpose scan individually, then test the following representative-selection block.

All cuts include the existing `#check` after the named final theorem. Every earlier declaration and literal entry is retained exactly. Each file imports only `PhysicalSymmetry35Review`, has a distinct `Packing35.PatternPrefixCReview`, `Packing35.PatternPrefixDReview`, or `Packing35.PatternPrefixEReview` namespace, appends the exact reports for its claims, and closes that namespace. A common ordinary comment identifies diagnostic scope and marks the inherited full-source header historical.

The planned separate hosted request is **five modules / 78 reports**: Geometry 23, Physical Symmetry 37, C 4, D 5, E 9. Each prefix keeps the previously selected 180-second cap; global runtime and trusted axiom gates are unchanged. The modules are independent of one another after their common dependency, so a failed prefix does not block attempting the others.

If C fails after successful B, the next bound becomes the narrow boundary. If C passes and D fails, the involution addition becomes the boundary. If D passes and E fails, further isolation belongs within the four additional claims in E. If all pass, the next untested claim is `pattern_card`. These are planned interpretations, not observed outcomes; a boundary includes the preceding prefix context and does not by itself measure a theorem's standalone resource use.

## Source integrity

`prefix-construction.json` pins each byte cut, original prefix hash, namespace rename, common preamble and appended suffix. The static verifier reconstructs the sources byte for byte, validates each introduced-claim interval, checks the actual successful A/B observations, and preserves the full source and earlier manifests.

```sh
python3 -B c3333-pattern-prefix-diagnostic-v2/verify_static.py --check-manifest
```

The independent source-shape review found no remaining boundary, namespace, import or report-count blocker. Neither that review nor the local checker ran Lean, a solver or a network operation. Full Pattern acceptance and target acceptance remain separate, unestablished obligations.
