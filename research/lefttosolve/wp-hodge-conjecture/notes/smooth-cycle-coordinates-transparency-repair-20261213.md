# Smooth singular coordinate comparison: native rewrite failure and candidate repair

Native [job 151176758811](https://github.com/tharunekam/math-work/actions/runs/49144465591/job/151176758811) compiled the complete predecessor scheme on source 8ff439a2aa83b39d0f16b207ec85e45efcf59892. All 146 preceding strict pass records exactly match receipt 49137908140. 362 native command records, 361 successful, one failed. The failed source is 7769adabd2a8aad1335a71d808dfe69c81c492c5; the compiler reached line 50 at 18:26:03 UTC on December 13, 2026. It reported that rewrite could not find e (e.symm ?c), and explicitly explained that the two presentations of homology are not type-correct under implicit transparency.

The repaired proof leaves the successful rw [he] intact and applies congrArg to the linear equivalence's explicit inverse equality, evaluating at bc l, rather than pattern matching through the semireducible homology definitions. The last equality is the coordinate definition and pinned Mathlib Basis.repr_self_apply. No statement, imports, manifest or checker flags changed. This is a proposed repair, not a compiler verdict. No new theorem credit. No local Lean executable was found.

The actual artifact 16689512453 was downloaded: 40542 bytes, SHA-256 23e46bd095445be933ed50ea8f48e2a88937cf6222951209847df1a48bf80155, exact metadata match, ZIP member CRCs passed, native JSON parsed and worker/run binding confirmed. Native command records are recovered separately from job logs.

W390 already has a signed landing and the current canonical proof blob matches. H2 stock receipt accepted, fresh canonical lookup returned 404. No site queue inspection in this run, no duplicate filing, no new cash target, no changes to either census baseline.

Geometric realization of pure closed forms and actual period comparison remain open; the coordinate theorem concerns singular duals only.
