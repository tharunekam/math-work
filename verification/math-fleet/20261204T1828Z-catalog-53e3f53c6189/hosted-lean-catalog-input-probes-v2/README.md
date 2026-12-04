# Exact northwest input-row probes: revision 2

This packet retries the same 15 modules and 119 theorem reports after a two-character source correction in CornerPrefixRowReview. The local accepted annotation now parenthesizes the entire Boolean conjunction before comparing it with true. No other Lean source, generated input hash, theorem statement, runtime pin, or resource limit changes.

## Actual prior result

Run 47411501474 at commit 7044b387a5f85a22cf7d50e7b1167f85bde3b1ea compiled CornerIncidenceReview successfully in 7.005776655 seconds. Its exact source matches the incidence module in semantics v3. All 21 incidence axiom reports are present and permitted. CatalogInput35 also compiled successfully. CornerPrefixRowReview reported two related type errors at lines 53 and 57; the first, exterior, and boundary probe modules were skipped because that dependency failed. The whole request failed.

The exact 45,037-byte receipt has SHA256 ea86b06f6be55fa0c3cefb6de4e30eb7cfa8f5062fe1663a121eb7a2bb3075c5 and immutable blob f128d8ce91a0054ebf8d66ae07fc11bd07781900. ERROR-SOURCE-REVIEW.json preserves the diagnostics and narrow repair explanation.

## Reproduction and scope

The unchanged generator and archive reproduce CatalogInput35.lean before driver validation: 1,675,191 bytes, SHA256 e0a2c8e838c5dbe0f8969b43fcfbacda72c4aee4f8b974ab11912599461e3b6f. That generated file is checked during static preparation and recreated by the hosted shell; it remains omitted from the committed packet, as in revision 1.

The checks still concern only the same 23 bounded input rows. Source compilation retains its 1320-second aggregate budget, followed by 180 seconds for the axiom audit; the container cap remains 1530 seconds and the outer deadline remains 3300 seconds. All individual module caps remain unchanged.

STATIC_REVIEW.json records actual preparation checks, including running the unchanged generator and the modified driver's request validation. PACKET-MANIFEST.json records the committed files and the separately generated input. replay.yml is an exact copy of .github/workflows/c3333-catalog-input-probes.yml.

The corrected row proof and skipped probes still require actual Lean acceptance. official_checked, full_root_accepted, full_target, publication_ready, new_modules_kernel_checked, and hosted_job_started remain false.
