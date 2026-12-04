# Publisher supersession fix

PR: https://github.com/tharunekam/math-work/pull/180
Head: d07948f2905ed8b8e1176bca45b66f9cf0a47a3f
Base: b8fee398233413bd080e32d2b0213e69fc79ec36

Independent review passed. The root reran all 41 publisher tests successfully; the preserved complete regression log contains 56 passing tests. The patch is awaiting CI and merge. This record does not assert deployment of the separately installed publisher executable.

The guard uses canonical solution-file occupancy to avoid obsolete positive-route retries. A canonical proofs/ file may encode a proof or a refutation. Only an accepted positive verdict and its exact blob can support a positive parent-closure claim; the new superseded report is scheduling state, not such a claim. Original signed manifests, receipt inventory, and consumed-retry accounting remain unchanged.
