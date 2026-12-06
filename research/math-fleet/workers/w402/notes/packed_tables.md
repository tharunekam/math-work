# Direct access to the finite graph certificate

The paired distance-nine theorem passed the pinned Lean 4.33.1 kernel in run 47581557271. Its complete 251-row replay took about 115 seconds on the native Windows runner. The original seven remaining distance checks and the seven-file stock check have been submitted.

## Numerical representation

The packed candidate stores the row-length words, row-data offsets, row data, and base masks as natural numbers. Each lookup uses natural-number shifts and remainders. The pinned kernel implements these operations directly. Its source contains no corresponding array-lookup primitive. Actual timing of the new representation requires the kernel replay.

Every one of the 4,449 original row-block pairs and 2,226 original base masks has been recovered exactly from the packed integers. The table decoder also reproduces zero defaults after the finite arrays. These comparisons cover all eight distance certificates and their original 71,134 graph rows.

The source comparison and reconstruction are recorded in `checker/packed-tables.json` and `search/packed_tables.py`. The independently computed source hashes bind all seven generated files.

## Shared graph lemmas

The prerequisite reduction contains the common graph definitions and lemmas used by the numerical children. The generic source comes from the existing far-distance proof, together with the two existing automatic-witness definitions used at distance four. The declarations common to the short-distance proofs were compared individually. The missing-neighbor alias resolves to the identical theorem already present in the reduction.

The resulting file sizes range from 1,524 to 466,059 bytes. Each numerical child imports the common prerequisite and contains its own exact finite certificate and public theorem.

## Verification status

The packed candidate and the shared-prerequisite layout require fresh Lean and official checker acceptance. The accepted distance-nine receipt applies to the original paired source. The complete bounded graph theorem is still in progress.

The source used to inspect primitive kernel reductions is pinned to compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. [Kernel implementation](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/kernel/type_checker.cpp)

## Concrete source replay

The independent packed-source reader reconstructs the complete original Lean numerical source byte-for-byte for each distance from two through nine. A timed kernel comparison uses the same sixteen graph rows beginning at index 7,040, followed by the complete packed distance-nine theorem. The comparison records commands, source digests, exit statuses, axiom audits, and object-file digests separately.

Three separately attributed W51 probes are included with this substantive native replay. Their immutable UTF-8 byte lengths are 8,253, 2,574, and 899. The earlier stock-wave potential probe used a character count in its byte-length guard and can reject the source before invoking Lean. The corrected probe validates both the supplied SHA-256 and Git-blob digest.

## Native official checker

The native Darwin replay invokes the canonical `tools/check.sh` with its original source blob 86418813a1ec40ac6f59c89920c7201c5788af1a. The job installs the pinned Darwin Lean 4.33.1 release and GNU Bash/coreutils, verifies the FormalConjectures and Mathlib revisions, and retains the original JSON verdict bytes. Its assigned files are the two prerequisite reductions followed by the complete distance-at-least-six theorem.
