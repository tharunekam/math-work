# Native matching replay 48285705391 — partial failure and parser repair

Official job 148239676066 completed failure on 2026-12-09 at 19:21 UTC. Worker checkout 654983cd0be5236617c7a0691ebe835aa9d9db95; Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6). Immutable request blob 2cf5eef8245d10e37137f94963d89476a4092bf4. Artifact 16325567215, 354931 bytes, SHA-256 ce6984c2b8ed00cfcb7e42e9152bf93e182ef9cf9c5faadc035efab798fd5b41 matches downloaded bytes, API and upload log. Nested oleans.tar.gz SHA-256 50fdd9c96cc77627494faa292189b9b0abf9dfc123053402b703bb7925f3d768 and all three archived object hashes independently checked. Helper exits 0,0,0,1,1,1,1,1,1,1; Blowup, BlowupCount, MultiplicityLink compiled; 15 named audits list only propext, Classical.choice, Quot.sound. No new core credit. Native artifact helper-3.stdout records unexpected token 'omit'; expected 'lemma' at PhysicalMultiplicityLink.lean line 166/167. The documentation comment directly precedes scoped omit; change to ordinary comment, retaining both previous omit directives and theorem statements. Six downstream failures follow missing dependency. New source pin e3417505d2850dd4977e783b633d1c763a138b97. Request is pinned anew; no native verdict yet. Local lean/lake/elan absent, git DNS failed. Source Git pins checked against current head 1cf9823ade6be9b4bac8f7d957f601792150a1a5; compiler binary/source SHA-256 not independently recomputed.

| Module | request pin | current pre-repair pin |
|---|---|---|
| FleetHelpers.Blowup | e20876a0800f7d797e62a7e361572462cc7ce255 | e20876a0800f7d797e62a7e361572462cc7ce255 |
| FleetHelpers.BlowupCount | 0f7876ac6032e629ae79fd2115f5c1aef1e08edf | 0f7876ac6032e629ae79fd2115f5c1aef1e08edf |
| FleetHelpers.MultiplicityLink | 8e382550c26dc4d8ba7e96f15d2107f56b6a7d18 | 8e382550c26dc4d8ba7e96f15d2107f56b6a7d18 |
| FleetHelpers.PhysicalMultiplicityLink | 0ba262ca989402b3b9436fbaa8105aaf69190148 | 0ba262ca989402b3b9436fbaa8105aaf69190148 |
| FleetHelpers.PhysicalPairCount | 2f0f121157d2ea6db55ae1b0d1c5af2b058f9550 | 2f0f121157d2ea6db55ae1b0d1c5af2b058f9550 |
| FleetHelpers.PhysicalFibrePatterns | f2e17fd7252b9cb6a11f22f4da74ea215b64de9e | f2e17fd7252b9cb6a11f22f4da74ea215b64de9e |
| FleetHelpers.PhysicalTypePatternCount | 1b838a162f991cbb36ce6ead1d9e9ea0a0386143 | 1b838a162f991cbb36ce6ead1d9e9ea0a0386143 |
| FleetHelpers.PhysicalSingletonCount | dacef052c7b936446b5163882b0182d087a73966 | dacef052c7b936446b5163882b0182d087a73966 |
| FleetHelpers.PhysicalPoolUncrossing | 8cf9b8be67f43041361dff357cb322a643e146c4 | 8cf9b8be67f43041361dff357cb322a643e146c4 |
| FleetHelpers.PhysicalCompanionMatching | 21f46eb7b03ac6f402a3ec590b775696556c04d2 | 21f46eb7b03ac6f402a3ec590b775696556c04d2 |

Foreground checkpoint and upper strands untouched. Root IN_PROGRESS.
