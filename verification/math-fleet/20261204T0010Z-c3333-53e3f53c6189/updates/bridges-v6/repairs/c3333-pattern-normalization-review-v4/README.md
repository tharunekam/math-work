# Pattern normalization V4: symbolic transpose proof repair

This is a fresh, **uncompiled** full source revision. It preserves every original theorem statement, definition and literal array/list, and adds two explicit helper theorems with axiom reports. Frozen V3, earlier source packets, and existing hosted packets are unchanged.

## Actual diagnostic evidence

Hosted prefix run **47272520641**, job **144838304010**, tested exact prefixes of full V3 at evidence commit `6aef4870d16b302016dbd51dbb19d425e656411f`. Its genuine receipt is copied to `reference/failed-prefix-v2-receipt.json`: 25,225 bytes, SHA256 `1fb935b2e54ef58c1c06aeab5892a6be0f512deb77eff2c0edbd4a6ea1f484f2`.

| Prefix | Last theorem | Outcome | Seconds | OOM-kill counter |
|---|---|---|---:|---|
| C | `transposeRaw_bounded` | Passed | 32.830 | 0 → 0 |
| D | `transposeIndex_involutive` | Exit -9 | 47.640 | 0 → 1 |
| E | `normalizeIndex_mem` | Exit -9 | 47.042 | 1 → 2 |

The C-to-D retained-source delta consists of the `transposeIndex` definition, its involution theorem, and its progress marker. D and E had no compiler error messages, no recorded scheduler stop reason, and unchanged 180-second caps. The memory evidence supports an OOM-related failure at this boundary; it does not provide a peak-memory measurement. Geometry, PhysicalSymmetry and C passed, producing 64 audited reports. The diagnostic request as a whole failed.

## Exact source repair

The previous source is 34,580 bytes, SHA256 `43edc5cc8dc98d69f7679093d7dd313c4c139394ba50c4eaec7626700a397162`. The new source is 36,435 bytes, SHA256 `3a42f9fb0eb56740c040531538f17fe64cdfef6a339bcf6364a3d92ced77be45`.

Two new helpers describe the existing transpose table:

1. `transposeRows_parity` certifies its exact equality to `Array.ofFn (fun i : Fin 658 => if i.val % 2 = 0 then i.val + 1 else i.val - 1)` using ordinary trusted `decide +kernel`.
2. `transposeRaw_parity` derives each indexed value through that equality, `getElem!_pos`, and the pinned `Array.getElem_ofFn` theorem.

The three original transpose proof bodies use this formula for boundedness, involution and absence of fixed points. Their statements and the intervening `transposeIndex` definition are unchanged. The local `numeric_lower` fact in `representatives_lower` also uses the formula symbolically, replacing its universal finite scan. The rest of that proof is unchanged.

An even index below 658 is at most 656, so adding one stays in range. An odd index is positive, so subtracting one stays in range and makes it even. Applying the operation twice returns the starting index; neither branch fixes its input. These are symbolic arithmetic facts. The closed table certificate connects that reasoning to the actual saved data.

The new helper pair and three transpose proof bodies are copied exactly from the independently reviewed conditional parity candidate. The full integration review additionally covers the `numeric_lower` replacement and preservation of the original module.

## Audit inventory and resource policy

- All **24 original theorem names and statements** remain, with all original axiom reports retained in their original relative order.
- The two helpers add two explicit reports: **26 reports in this module**.
- The intended full bridge job therefore has **12 modules / 191 reports**, retaining all 189 previous reports and adding these two.
- The import remains only `PhysicalSymmetry35Review`; all definitions, literal data and 14 original progress markers are unchanged. Two helper progress markers are added.
- Four old theorem bodies change: the three transpose theorems and the local ordering fact inside `representatives_lower`. All other original proof bodies are unchanged.
- There are 11 remaining explicit `decide +kernel` sites, including the new closed certificate. No native decision procedure, hidden axiom, opaque proof bypass, weakened hypothesis or unchecked acceptance path is introduced.
- Source options, runtime policy, and hosted resource caps are unchanged. The intended full-job caps remain 900 seconds for Pattern and the existing global 1320+180-second bounds.

The closed certificate and remaining finite proofs still require actual bounded Lean execution. This packet establishes neither kernel acceptance nor a runtime/memory bound. It does not establish catalog completeness, CNF extension, UNSAT, or the official target.

## Packet contents and local check

`source.diff` and `repair-construction.json` record the complete old-to-new delta. `theorem-inventory.json` records all 26 declarations and distinguishes the two additions. `source-provenance.json` binds the exact inputs and genuine failure receipt. Pinned array API excerpts and the earlier independent parity review are retained under `reference/`.

`verify_static.py` reconstructs the exact new source, compares all original statements/definitions/data, checks the precise changed-body inventory, verifies the explicit reports, reconstructs C/D/E from frozen V3 and matches them to the actual receipt, and checks the final manifest. It runs no Lean, solver or network operation.

```sh
python3 -B c3333-pattern-normalization-review-v4/verify_static.py --check-manifest
```
