# Exact full-V4 prefix diagnostics: F / G / H

This packet contains **three uncompiled diagnostic prefixes** of the exact frozen Pattern V4 source. It changes no original proof, definition, literal, option or import. Each file adds an ordinary leading comment, renames the one namespace, and appends the exact included axiom reports plus a matching namespace close. Full V4 and all earlier packets remain unchanged.

## Actual failure being diagnosed

Full hosted V6 run **47274716696**, at evidence commit `d560b54641fa42cf24e2a841edbb47b043f151b4`, failed. The raw receipt is retained as `reference/failed-full-v6-receipt.json`: **55,623 bytes**, SHA256 `bb42e2bf84768b3b2f1f5b239fc73783e58f4ef8f6e8da3b4b397b5a2cb58871`.

The eleven other modules passed, producing 165 allowed reports. Pattern V4, source SHA256 `3a42f9fb0eb56740c040531538f17fe64cdfef6a339bcf6364a3d92ced77be45`, exited **-9 after 890.105 seconds** under its unchanged 900-second cap. Its scheduler stop reason was null, compiler error list empty, and stdout/stderr hashes identified empty files. Cgroup counters changed from max=0, oom=0, oom_kill=0 to max=44, oom=1, oom_kill=1.

This records an OOM-related failure, but **does not identify an internal failed or completed command**. The elapsed time is not used to guess that location. No Pattern V4 theorem acceptance is inferred from the failed process.

## Diagnostic boundaries

| Source | Last included theorem | Reports | Original progress markers | Original byte cut / line |
|---|---|---:|---:|---|
| `PatternPrefixFReview.lean` | `transposeIndex_no_fixed` | 8 | 8 | 22,152 / 827 |
| `PatternPrefixGReview.lean` | `pattern_bounds` | 13 | 13 | 27,035 / 932 |
| `PatternPrefixHReview.lean` | `representativeFlags_eq` | 17 | 16 | 30,207 / 986 |

F tests the complete parity certificate and symbolic transpose block, following the three earlier size/catalog-bound facts. G adds `representatives_card`, `representatives_lower`, `normalizeIndex_mem`, `pattern_card`, and `pattern_bounds`. H adds `pattern_inside`, `pattern_transpose`, `pattern_no_fixed`, and `representativeFlags_eq`. The original `pattern_inside` theorem has no `#check` marker, which explains H's different marker/report counts.

H contains all eleven `decide +kernel` sites in the full source and stops at its last finite table certificate. The nine later physical-normalization theorems are deliberately outside these prefixes. This gives three useful boundaries without running more than three potentially long prefix modules.

The namespaces are distinct: `Packing35.PatternPrefixFReview`, `Packing35.PatternPrefixGReview`, and `Packing35.PatternPrefixHReview`. All three import only `PhysicalSymmetry35Review` and can be imported together for an audit.

## Hosted diagnostic scope

The planned request has **five modules / 98 reports**:

- Geometry: 23 reports.
- PhysicalSymmetry: 37 reports.
- F / G / H: 8 + 13 + 17 = 38 diagnostic reports.

Each diagnostic prefix retains the existing **180-second cap**, source options and trusted runtime policy. No timeout, memory allowance, source-policy bypass or axiom allowance is changed. The full source still requires all **26 Pattern reports**, and the full bridge still requires all **191 reports**. This diagnostic does not replace or weaken those requirements.

If F succeeds and G fails, the next investigation can focus on the added five-theorem interval, while accounting for cumulative resource use. If G succeeds and H fails, the added four-theorem interval is the next boundary. If F fails, the parity block itself has not been isolated from its earlier included facts; a finer prefix would be needed. A timeout at the diagnostic cap must be recorded as a timeout, not reclassified as an OOM or proof error. Even if every prefix passes, the remaining nine theorems and full-module acceptance remain outstanding.

The earlier C/D/E receipt is retained only as historical provenance. It tested full V3, so its C success does not establish acceptance of the rewritten V4 parity block.

## Files and narrow check

`prefix-construction.json` records every source hash, byte cut, retained-prefix hash, namespace substitution, suffix and ordered report inventory. `source-provenance.json` binds the exact full source and genuine failure receipt. `SOURCE_REVIEW.json` records independent source-shape review; `STATIC_REVIEW.json` records exact reconstruction and scope checks.

```sh
python3 -B c3333-pattern-prefix-diagnostic-v3/verify_static.py --check-manifest
```

The verifier runs no Lean, solver or network operation. It checks byte-exact prefix reconstruction, inventories, closed disjoint namespaces, unchanged frozen inputs and the observed receipt. Source review and static checks provide no kernel, resource or official-target acceptance.
