# Pattern V5 candidate: list certificate for the same array equality

This packet is an **uncompiled candidate**, prepared for a bounded certificate-prefix comparison before any full-module retry. It changes only the proof body of `transposeRows_parity` and the historical status comment. All 26 existing theorem statements, definitions, literal data, imports, source options, progress markers and explicit axiom reports remain unchanged. No public helper is added.

## What the actual observations establish

Full V4 source `3a42f9fb0eb56740c040531538f17fe64cdfef6a339bcf6364a3d92ced77be45` failed in hosted full V6 run **47274716696** after 890.105 seconds with an OOM-kill event. Its raw receipt is copied to `reference/failed-full-v6-receipt.json`, SHA256 `bb42e2bf84768b3b2f1f5b239fc73783e58f4ef8f6e8da3b4b397b5a2cb58871`.

The later exact F/G/H prefixes each stopped at their **180-second module timeout** in run **47279022803**, exit -15, with empty output and every recorded cgroup memory-event counter zero. Only the two dependencies passed, producing 60 reports. That raw receipt is copied to `reference/failed-prefix-v3-receipt.json`, 26,039 bytes, SHA256 `58e1ef6e840229680a3170dff9d51d8061a9ed06d789fbdc278c01ad685bd179`.

The timeout run does not establish an OOM, and neither run identifies the failed internal command. In particular, the original array certificate has not been individually timed. This proof-body change targets a concrete computational structure; it does not assert that structure has already been proved to be the bottleneck.

## Preserved statement and replacement proof

The statement remains:

```lean
theorem transposeRows_parity :
    transposeRows = Array.ofFn (fun i : PatternIndex =>
      if i.val % 2 = 0 then i.val + 1 else i.val - 1)
```

The old body decided the complete generated-array equality. The candidate instead checks one closed Boolean list certificate:

```lean
(List.zipWith rowMatches (List.range 658) transposeRows.toList).all id = true
```

Here `rowMatches i value` decides whether `value` is the adjacent-swap value at index `i`. The kernel decision contains no `Array.ofFn` construction, no array equality decision, and no repeated array indexing. Its concrete data are the retained literal table and the range of natural indices.

The rest of the proof is symbolic. Cached pinned array lemmas transfer the list certificate to an array-indexed fact. The already present `transposeRows_size = 658` theorem proves that the range and table have equal lengths, so `zipWith` cannot omit a valid row. An arbitrary in-range lookup then yields the expected value. `Array.ext_getElem?` handles in-range and out-of-range indices, using `Array.getElem?_ofFn` to identify the generated array without evaluating the full generated array in a decision procedure.

All other 25 theorem bodies, including the previously prepared symbolic transpose proofs, are retained byte-for-byte after comment removal. There remain 11 `decide +kernel` sites and 26 explicit axiom reports; the target of the one changed decision is different. The full bridge still requires all 191 reports.

## Next diagnostic and limits

The intended next check compares two four-theorem prefixes: the exact old V4 prefix through `transposeRows_parity`, and the exact V5 candidate prefix through the same statement. With Geometry and PhysicalSymmetry this is four modules / 68 unique reports, each certificate prefix capped at the existing 180 seconds. This comparison can distinguish the original certificate boundary from the candidate before a full retry. It is a separate diagnostic, not full-module acceptance.

The list certificate, symbolic extraction, and all remaining proofs still require actual Lean checking. No measured speedup, memory bound, kernel acceptance, physical catalog completeness, CNF extension, refutation or official target result is claimed. No native decision, unchecked proof, extra axiom or increased resource cap is introduced.

## Exact review materials

`source.diff` and `repair-construction.json` record the entire change. `API_REVIEW.json` binds the already cached pinned Lean array source and exact excerpts. `SOURCE_REVIEW.json` records independent proof-shape review. `source-provenance.json` binds the preserved inputs and genuine receipts; `STATIC_REVIEW.json` records the narrow preservation checks.

```sh
python3 -B c3333-pattern-normalization-review-v5/verify_static.py --check-manifest
```

The checker reconstructs the exact source, preserves the full 26-name inventory, checks the single changed body and pinned APIs, and reads the actual failure records. It does not run Lean, a solver or a network request.
