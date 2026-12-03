# Independent PR 104 source and actual CI review

**PASS.** [PR 104](https://github.com/tharunekam/open-math-agents/pull/104) at `b8bc4b8970bd097be0985092c68c3f4b818f2958` has authentic accepted native and normal-CI evidence. No receipt blocker was found.

The exact 464-byte proof SHA256 is `0658e3a7c4bdbeaa1aa4c41e24a1d2b3ab7afd93c566edf2ae4f1fb4f6939f0e`; Git blob is `3dfdfc9d76798c91afe333d7fe6e9fbb40cce390`. Immutable blob reads also checked the literal R1 prerequisite. H1 covers only positive n<=40. The proof splits those forty cases and uses `decide +kernel`. H2 for n>40 and the parent conjecture remain unproved by this result.

Native run46383607048/job141728375704 ran workflow head `5de13dbc…`, then separately checked out the exact candidate `b8bc4b…`. Its actual structured job report binds source/checker pins, candidate and checker revision, strict checker exit zero, and the accepted target with only propext, Classical.choice and Quot.sound. All12steps succeeded. Workflow head and candidate head are not conflated.

Normal run46385105671/job141733352559 records synthetic checkout `70e69ccb2272b001b5dee4e41b9409a8469250bc`. Independent commit readback confirms the expected parents and only the same added proof blob. All14steps succeeded. Existing artifact15361335044 is525bytes with SHA256 `165f3ddb41639a2b1ff3e8aa1b805dfcabd97ce43d9b37317ff16399134a7af8`, matching fresh API metadata. Its exact PR104 and accepted-verdict entries match the native verdict bytes. The normal workflow uses checker `|| true` plus a final accepted-verdict gate; no standalone normal checker exit is invented.

An independent PR read found the exact head open, non-draft and clean/mergeable, with one changed file and no comments/review-comments. W01 separately reports current no-duplicate/no-hold and unchanged checker/prerequisite gates and will refresh them before merge. That live gate work is owner-reported, not a duplicated independent broad scan.

Exact source, prerequisite, parsed actual native report, verdict and curated metadata accompany the machine-readable review. No merge, external credit, novelty or full conjecture completion is claimed here. No compiler run, artifact redownload or remote mutation was performed. Only unpublished redundant metadata was compacted after local ENOSPC; source/evidence bytes remain unchanged.
