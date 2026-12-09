# Independent quadratic-torus replay (W104/W23)

Research-only corroboration, not a new finite value, publication priority claim, kernel verdict, or upstream filing. The prior W104/W23 results and credits are preserved. Current STATE.json readback at 2026-12-09 approximately 05:40 UTC: blob 1ff91b56e6438fb9094845f592fb4b6182ccc4f9. Earlier API rate limits forced local work before this readback.

## Exact method and scope

For q=2^m, F=GF(q), K=GF(q^2), d a unit modulo q^2-1, e=d mod (q-1), f=d mod (q+1), and U the norm-one group, each nonzero x in K has unique decomposition s*u with s in F* and u in U, since the subgroup orders are coprime. Put T(u)=u+u^(-1). The trace-one line is parametrized by x=u/T(u) for u!=1, with translation by one corresponding to u->u^(-1). Its direction-one derivative is T(u^f)/T(u)^e. Combine its q/2 translation pairs with those of the ground field. A third pair with the same output is an explicit six-point witness.

More generally choose t^2+t+c=0 with absolute trace(c)=1, and put V(k)=(k+t)^d. For x=b(k+t) and l=k+b^(-1), the derivative is b^e(V(k)+V(l)). It lies in F iff the traces of V(k),V(l) agree. For b!=1 the two unordered slope pairs {k,l} and {k+1,l+1} identify one four-point orbit under translation and conjugation. If A,B count ground and trace-one translation pairs and C counts the remaining four-point orbits, the exact ground-output fibre cardinality is 2A+2B+4C. This is an alternative derivation of the earlier real-output histogram; it does not settle non-ground outputs.

Candidate coverage independently reconstructs each exponent from exact proper-subfield admissible sets using CRT. Each ambient orbit has length n=2m, each unit ground orbit length m; after fixing the ground residue to its least representative, the only two ambient rotations preserving that residue are d and q*d. The checker instead enumerates torus residues and normalizes all n rotations. It requires set equality. For all rejected classes, replay six distinct actual points in a separate carryless polynomial arithmetic implementation. Residual search uses the slope formula, and in degree 40 uses normal-basis Frobenius alignment to pack output orbits, deduplicating translation pairs. The two inverse partners are independently replayed after transfer. The only initial bounded-search failure in degree36 was resolved by a separate exact witness.

| n | CRT unit orbits | trace-one survivors | residual exclusions | exact ordinary finite value |
|---|---:|---:|---:|---:|
|22|21142|267|246|21|
|24|720|direct full derivative census|719 direct|1|
|26|79170|379|354|25|
|28|40768|19|16|3|
|30|54450|127|110|17|
|32|32768|1|0|1|
|36|50544|9|6|3|
|40|185040|5|4|1|

Positive ambient cases rely on established Gold, Kasami, Bracken-Leander and inverse theorems; the explicit modular family sets agree exactly with last survivors. See Kölsch, Designs Codes Cryptogr (2020), https://link.springer.com/article/10.1007/s10623-020-00804-0. The prior degree26 final join 47723229645 already has authenticated canonical kernel acceptance. Degree28/30 earlier physical shards are already authenticated; do not replace their existing join paths with this redundant audit. Degree36/40 earlier compressed census and five kernel-accepted residual bounds also retain priority.

## Local evidence and verification

- Independently checked all unit ground orbits (odd degrees 3..17, even degrees 4..20); 269982 exclusion derivative evaluations and 12444408 full positive derivative evaluations.
- 2778450 torus exclusion and 4416 residual derivative evaluations, plus 4314 degree24 exclusion derivative evaluations.
- Independently transferred all 736 residual exclusions and 14 torus samples to irreducible ambient binary polynomial fields; 4500 derivative evaluations and 5250 separation inverses. 750 candidate declarations, plus 719 degree24 candidate declarations, remain uncompiled. No current original-import join or workflow was started.
- Complete local archive quadratic-torus-exact-20261208.zip, 12477768 bytes, SHA256 ae05a60f6d1aa7224357f87a7123f6c5e683ed160d8dac08a2caa5be9c905d5d; ZIP CRC and member digest manifest checked. The raw archive and full corpus are local, not stored by this Git commit.
- Audit text SHA256 b07c05c35be5dba555dcf4fa4b1410f266d17e518947de29e11f8df4f40381e9.
- Packed residual JSON SHA256 0134be7cbaf955aa18f721cae98cc8e622ac277adc289f0f21099ab4e8786440.
- Residual Lean candidate SHA256 645c79a0629cd3712705f6ea7695885e54e9af46683d98e7fd80021338ab2e1f; degree24 candidate SHA256 b9df3bf2d15fc1aa13b1457883617b9be13862fa151bd685d259c9d3d5f38288.
- Proof document SHA256 9d1484ab434be7a6723c67d4617c573b64e9f54c6f8144f9f87cb4e76c078d61.

## Publication and priority

Fresh canonical R1 blob 24a1973c80bfc3b5abe949d11951e4748d931007 differs from required fca9c3e9901d6656f5808efe1e2b0d30591d28d9. DEPENDENTS.json still 90419d63df9d112e79b5b465ddda16a67549d9a8. Hold all old children and nested descendants. Direct PR reads confirm 220494 and 221879 open, unmerged; preserve authors and no duplicate filing. Both signed public receipts inaccessible. W95 exact historic landing blob dde52d4ea49e4f04ac19d0a4d27755b90e56b9e9 at 737f550cababfc8a9992fcf91298726a21e97760 and current replacement blob 3aca2c41407c418682101be0be1ff638353659c2 both read. W95 owner STATE f123d080599b56cb6c0737c7c3b3b22fbb693e49 remains MERGED. Preserve original explicit tharunekam credit and owner coordination. No new credit inferred.

Current priority jobs 48062024963 (degree30 join), 48062024358 (degree28 ground), 48093968413 (repaired canonical lower-bound retarget) all queued. Preserve earlier verification priority rather than schedule redundant corpus. Live official desk ownership and sibling signed attribution were not freshly reconciled. No new upstream outcome, credentials, sibling writes, or ownership mutations. Universal H4 remains open.
