# Independent registration input and receipt audit — MO 361229

Snapshot: `290fb0f51141da4aef9d2d03937f7137d17b6e12` on W29, with live generation 7 still owned by the existing foreground run. This is a read-only review of its sources and receipts, not a replacement Lean check or a publication authorization.

## Exact staged bytes

Independently downloaded the fourteen source files as bytes, recomputed SHA-256, and compared each byte length and digest against both `reduction-candidate/filing-layout.json` and `receipts/official-registration/fourteen-file-static-lint.json`. All 14 matched both records. The maximum was 460,639 bytes (deep arithmetic geometry leaf); all are under the 524,288-byte cap.

## Independent archive reconciliation

Decoded the three committed accepted receipt envelopes for run [47496982369](https://github.com/tharunekam/math-work/actions/runs/47496982369) with an independent base64/ZIP/DEFLATE implementation and SHA-256 (checked against the standard "abc" vector). Recomputed each envelope's inner ZIP SHA-256 and every listed archive member SHA-256, including the archived exact target and ancestors. Compared each case's file set against the chain determined by the static lint parent map, and compared the archived source bytes to the current candidate layout. Inspected the original nonce-bound final axiom audit.

| Case | Verified members | Inner ZIP SHA-256 | Current-input classification |
| --- | ---: | --- | --- |
| R1 | 33 | b31a7b2513436be1c763b0ebb63b59e2a832afbbab4da55d2b55f8b359395c5a | Current |
| R1.H1 | 34 | 6f93d07fe1627f5b98125d89c11aa64808f57997c28b846d9dda2e376413053d | Current |
| R1.H3.R1.H1.R1.H1.R1 | 36 | f6e03354946f59e7fc330749d1971ddc538da020c796cfedc332d51f3593c98d | Superseded target and parent |

All three receipts have stock checker exit 0 and verdict accepted at checker commit `bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5`. Their archived statement identity records agree (blob `0ec1853d52ffe5390d61cb3945f2c1a89d3907ef`, SHA-256 `40035a1768af2c30bb4ff77f25bd562dae5a2bda33473aee72970ce0d0c257e5`); the statement member itself passed the member-hash check. Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` agree. Final declarations have exactly the allowed axioms, `propext`, `Classical.choice`, `Quot.sound`. No upstream merge is implied.

The superseded arithmetic reduction has archived target digest `9a5070142a67da18b1afd8cbac1837458999a5d4a607b99c59baee4a422783d7`, not current `6cb1651f6193304866cb44f7bd13092749163682f71490d2297d7e0b2d298d3e`. Its archived parent R1.H3.R1.H1.R1 also has digest `98c38955c3210815eb4474726f058a33cbe193fb92954546935e390ef9aed5a0`, not current `bbe6dd9728e7ac15804ead26148521fe1c3111defdb8fe02fe468e97703395d5`. It cannot discharge the current case.

## Matrix revision coverage, not acceptance

The stock matrix at `d1f05c68ed3147cd2110ee24f538e7b585f715cf` exactly matches the reviewed current source/ancestor digest vector for six cases: R1, R1.H1, R1.H2.R1, R1.H3.R1, R1.H2.R1.H2, R1.H3.R1.H2. Eight cases differ in the target or an ancestor.

The newer seven-case `verification-official-tree/matrix.json` at the reviewed snapshot matches five cases: R1.H3.R1.H1.R1, R1.H3.R1.H1.R1.H2, R1.H3.R1.H1.R1.H3, R1.H3.R1.H1.R1.H1.R1, R1.H3.R1.H1.R1.H1.R1.H2. Two leaf targets in that matrix have been superseded again:
- R1.H2.R1.H1: checked request digest `b593bb61ebd93d969becb96346b0dd5fd11c99eb966d0696f7e0d69f1eced9ed`; current `dbf14f98d7bde94667db1f75e0202c05ecb3775a9b6e73c27637b0f4667a2f1f`.
- R1.H3.R1.H1.R1.H1.R1.H1: checked request digest `3676f655f8b8397d6f4aa07ff25526788bbd577a71f0fbd146ac80c24c576842`; current `ef48e93c01c7e644a2f8b55af6fb8a3be926b922e6e62af17abb29536a7896ef`.

Thus neither of these two matrix snapshots covers the current digests of those two leaves or the revised positive-characteristic component leaf R1.H2.R1.H3 (current `a3a9a3850522118f368d0520f910e356f256ff0213c87393e0a5d181dcdd6a3f`). Other foreground checks may already cover them; inspect their exact pinned inputs before scheduling further cases. This is a coverage distinction, not a claim of three compiler failures.

Live stock job 145602179433 (R1.H2.R1) completed successfully and its log reports artifact 15923912621 uploaded at 08:30:11Z. The artifact was not among the three committed envelopes reviewed here. Archive and reconcile its actual verdict and inputs before counting it. The unrestricted eight-module run [47495980427](https://github.com/tharunekam/math-work/actions/runs/47495980427) remained in progress when inspected; the publication deconfliction audit [47496374624](https://github.com/tharunekam/math-work/actions/runs/47496374624) was also unfinished.

**Decision:** the first wave has two genuine current-input archived stock receipts. Do not infer completion or file any wave solely from these results. Preserve the existing owner's foreground compiler work; do not launch duplicate checks or change the registry. The full end-to-end green gate and actual per-file official acceptance still apply.
