# A343411 H1 admission

**No target blocker found.** At 2026-11-30 10:08:53 UTC, this exact finite leaf is eligible for a fresh fenced take after the controller releases its currently held A352632 target. This audit creates no ownership.

- Main: a2e84e16313577c6f3c368337a65aff55477d991.
- Control: 9b829b102e80273caf0c1c53ab4bf77da7f95995, revision 521, blob 21e25abd746835f8992dd4659d1a468e7c6338ff.
- Default shard: w08. No exact-target record or assignment override exists. The w08 lease still holds A352632 at this snapshot.
- Exact proof and parent proof: both HTTP 404. Canonical publication branch: HTTP 404.
- All-state target and canonical-head PR searches: zero results. All three open PRs targeting main were checked by changed filenames; none touches this family.
- Cached family inventory contains only the original R1 reduction. Complete bounded comparisons of 142 and 245 changed files carry that inventory through current main with no family changes. No descendant reduction or compositional closure was found.

## Literal source and checker compatibility

REDUCTION.lean and STATEMENT.lean are exact source copies from authenticated current main. The reduction Git blob is 0976990df6febd83f3b25b0c43973fa130f4d99a; the statement blob is bbed0f3197d9b8cf68c9a4783b53e9d622b488cc. Both match frozen checker commit e191f84ed55c2358d609a1160837cbc1397e06bd.

The exact H1 quantifies natural n with n <= 200, then assumes 1 < n, and requires natural x,y,z,w with x,y,z positive and x^3 + y^3/2 + z^3/3 + 2^w = n. The cases n=0,1 are vacuous; w may be zero. The target is OMA.R_oeis_a343411_R1.H1, imported from OMAReductions.R_oeis_a343411_R1. H2 and the unbounded parent remain outside this finite target.

## Policy and next action

Official checker files, check-proof, and catalog/admission annotations are unchanged. The only inspected operational policy delta makes batch shards wait for an exact trusted cache; it does not block this proof type. Details are in POLICY_DELTA.patch.

The controller can checkpoint the queued A352632 verification, release its exact-target lease while retaining w08, and perform the fresh guarded take for A343411. Recheck live ownership and any intervening admission changes before that transition. No proof, runtime check, target claim, or remote mutation was performed by this audit.
