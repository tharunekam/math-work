# Native restoration checkpoint during the executor outage

This checkpoint records completed native work observed before the executor outage near 05:14 UTC on 2026-12-07. Native filesystem and process survival after that outage remain unverified. Later searches in the JavaScript code-mode runtime have separate immutable packets.

## Completed saturated E218/H18 high-deletion census

The scope is saturated ordinary E218 on fourteen points, at least 61 arcs, at most 18 holes, and maximum ordinary thirteen-point deletion at least 173.

The complete unconditional E173 roster has 13577 classes. Filtering at zero required arcs and H at most 18 leaves 2705. The filtered raw roster SHA256 is ec4cffb9e25297e357baf890629429f82ba6f70aa3043ec97e2111ebdbe4b25c, with 1442718 threshold calls. Exhaustive orientation enumeration gives 834296 assignments and 30007409 nodes. Restoration checks 16446678 incoming choices, 255831689 outgoing choices and 1825871031 repair branches. It accepts 4467 directed restorations and 742 distinct labelled ordinary children.

All 138 E174 classes pass the same hole filter. The selected raw SHA256 is 14fe61a1ee72442f27536985356d108f36f27da46ac350f10421ea0c413536e5. Their 15033 orientations require 738617 search nodes. Restoration checks 770325 incoming and 8076713 outgoing choices and yields zero children.

The 742 labelled children normalize to 245 ordinary types. Direct independent checks verify edge count 218, ordinary tetrahedron-freeness, full ordinary saturation, and maximum thirteen-point deletion exactly 173 for every label and representative. All 245 representatives pass the independent A61/H18 decision in 13086 calls.

Canonical raw roster SHA256 is 4412e9aec39525bb576c5db0152e69daa4c23743e08e6a4351301b904d52e43e.
Labelled raw roster SHA256 is 4522fd0adf82e914b0b44d93366f3c5ab73496a0b77ba9659e13e13dc1b5f704.

Local relative directory is reconcile/e218h18-saturated. Its completed outputs include classification.json, classification.log, classes.gz, labelled.gz, filter.json, parents173.gz, parents174.gz and the lane JSONL journals.

Source SHA256 identifiers are
- enumerate.cpp 7410b39d0a474c357262a7c42d9a7557f09145312912eb10d16ea82c36a70df8
- restore.cpp cbd2dccd436205c5ad93ea2b5647a97bf2de982333c7780adee064834d57d59f
- run.py 487e08a1f92702b1092634096699d982b75cb870f1bdee7ca41f45b3d17503f5

The complete source/output upload awaits native workspace recovery.

## Completed E272/H21 lift on the 245 types

Local relative directory is reconcile/e272h21-from-high13. This test targets saturated E272/A75/H21 on fifteen points with maximum ordinary fourteen-point deletion 218.

Enumeration on the 245 inputs finds 1721 row assignments in 190588 conflict-search nodes. Restoration has 396 incoming choices, 396 outgoing choices and 2640 repair branches, with zero children.

A second complete native pass matched all per-class counts, stream digests and restoration totals. The separate independent row-domain replay was still running when access failed. Its emitted rows had reached parent 244, while the final comparison log was still empty. Completion of that additional replay is pending.

The last observed independent output file was second-rows.tsv, 126775 bytes. The driver was independent.py and used the retained by-rows implementation from w67-dec6/e173-hole16.

The paired native result is complete in its stated high-deletion scope. A final portable packet with the additional independent row-domain comparison remains pending.

## Interrupted long jobs

The E272/H25 high-parent census was last observed at 15232 of 32684 E219 parents, with 5275512 orientations and 2154401931 repair branches, yielding zero children so far. The durable earlier checkpoint is tree 5365117758cba95b889a842f855d764d1d8df32e, published in commit 4721137379bee4104e0dbc12f79b0d9bd7b6c443. Its 7872 completed parents contain 2155642 orientations and 574881090 repair branches.

The full H25 census remains incomplete. Its source files are frozen by hardlinks in checkpoint-001 and should be preserved when resuming.

The E334/H24 row-marginal searches and the refined E272/H21 row-marginal searches were also interrupted. No full exclusion is credited from those partial streams.

The proposed E218/H18 low-ancestry sweep had not started successfully before the outage. Its intended directory was reconcile/e218h18-low. It requires the complete E172/H16 predecessor roster and saturated ordinary augmentation, followed by the A61/H18 direction test.
