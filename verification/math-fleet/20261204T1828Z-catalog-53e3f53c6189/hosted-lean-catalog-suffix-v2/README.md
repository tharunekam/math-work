# Actual northwest input suffix: reserved identifier repair

This packet checks the 2,679 actual input rows numbered 53841 through 56519: the 2,017 saved counter rows and 662 catalog-blocker rows. The new suffix module proves exact equality of their complete signed lists with slices decoded from CatalogInput35, then derives satisfaction by the same constructed physical assignment.

The actual import closure contains 30 semantics-v4 modules, the generated input table, and CornerSuffixInputBindingReview: 32 modules and 224 theorem reports (115 baseline declarations and 109 helper declarations). CornerSlotDecodeReview is excluded because it is outside this import closure. Every required module is compiled afresh; no pending dependency is assumed accepted and no unverified object reuse is requested.

## Input and proof identities

The suffix source is blob 611857aac630076d0cb7b3a2e155e81ce1e9116c, 6570 bytes, SHA256 206cf40fded63065116e872a8246d71214260d8253c6eca7dcb45d15ba9b238c. It has nine public theorem reports. Its helper-proof closure uses immutable semantics-v4 manifest dce6a668858c53d4a94cc5698f98d740f145f189. The corrected numeric and blocker-data sources are included with exact hashes.

The unchanged input generator is bound to SHA256 08a75da3d5a2ef58f2d72931063634e9514764c9db260814d472e9e5d3d98a49. It recreates CatalogInput35.lean from the pinned archive before the driver's validation: 1,675,191 bytes, SHA256 e0a2c8e838c5dbe0f8969b43fcfbacda72c4aee4f8b974ab11912599461e3b6f. This generated file is validated during preparation and recreated in the hosted run.

## Execution and status

The packet retains the semantics-v4 source budget of 1800 seconds and audit reserve of 180 seconds, giving 1980 seconds inside a 2010-second container cap and the unchanged 3300-second outer deadline. Every per-module cap is at most 240 seconds. The fresh compile container retains the 6 GiB/two-CPU/network-disabled/read-only-input restrictions. Exact source, import, declaration, pin, resource, and complete axiom-report checks remain mandatory.

The workflow is .github/workflows/c3333-catalog-suffix.yml, copied exactly to replay.yml. This prepared packet is intended for launch after reviewing the semantics-v4 result. If a pending dependency changes, the packet must be updated and validated again.

STATIC-VALIDATION.json records preparation checks. source-manifest.json records the minimal import closure, and PACKET-MANIFEST.json inventories files and generated input separately. All preparation-time official_checked, full_root_accepted, full_target, publication_ready, new_modules_kernel_checked, and hosted_job_started flags remain false.

The full 53,840-row incidence prefix, complete concrete RUP refutation, and final A214294 theorem remain separate obligations.

## Revision 2: observed parser failure

The first suffix run 47417252631 failed only in CornerSuffixInputBindingReview after 8.608 seconds. Lean treats matches as a reserved token, causing five parser errors and four dependent unknown-identifier errors. All 31 prerequisite modules passed, with 215 permitted reports; no memory events or timeout occurred. This revision changes exactly seven whole identifier occurrences from matches to rowMatches and preserves all nine theorem names, proof bodies, and resource limits.

ERROR-SOURCE-REVIEW.json records the exact diagnostics and receipt identity. No theorem from the failed suffix module is counted as accepted. The complete corrected request still requires a fresh successful compile and audit.
