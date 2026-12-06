# Complete native exclusion at eight missing PG triples

For an assumed fourteen-point five-cover of size at most 69 retaining 44 PG triples, write E for the non-PG old triples and P for the link pairs. Then |E|+|P|≤25. Every four-cap must contain an E triple or P pair. The ten-pair union bound yields |E|≤14 at eight defects; the native joint cap exclusion at 11 pairs and 14 extras rules out |E|=14, since then |P|≤11. To apply the joint search for exactly 11 and 14, pad with arbitrary distinct unused pairs and noncollinear triples (78 and 234 available); coverage is monotone. Thus |E|≤13.

The independent budget-13 six-subset screen in pg-six-budget13.md gives seven allowed orbits, with 8736 labelled masks. For each size s=7,8, generate all extensions of allowed (s−1)-sets and keep only sets all of whose immediate subsets are allowed. Every true old-row cover passes this hereditary condition, since an uncovered five-row for a subdefect set is also uncovered for the larger defect set. Then screen one representative of each projective orbit for existence of an old-row cover by at most 13 extras. The extension source checks orbit disjointness and coverage explicitly. Seven-defect screening leaves three orbits (2808 labelled masks); eight-defect screening leaves two orbits (585 labelled masks), represented by 278647 and 1100587501872. No unknown result remains.

For each eight-defect representative enumerate actual noncollinear triples, branching on an uncovered old five-row, and stopping at the first covered state. A putative cover E contains some enumerated terminal prefix F⊆E: at each step one of its triples hits the chosen uncovered row. The old-row oracle only prunes impossible states. Unlike that oracle, raw enumeration retains all distinct triples, including ones with dominated row masks, because they may differ on four-rows. No selected triple can recur since all rows it hits have already been covered.

For every terminal prefix F, form the old four-rows containing no retained PG triple or member of F. A putative cover provides a pair transversal of these rows of size ≤25−|F|: take P and one arbitrary pair inside each unused triple of E\F. Each row not hit by P must contain one of the unused triples, hence contains its chosen pair. This replacement avoids assuming saturation. The residual-link search tries all pairs contained in an uncovered row up to equal or dominated residual projections, which preserves existence. Top-gain and disjoint-support packing prune only when the required coverage is impossible; failures are cached by residual and budget only after contradiction. There is no link-search cutoff.

The first orbit yields 2208 terminal paths (lengths 12 or 13); the second 18 (length 13). All 2226 paths, totalling 1088384 exact residual-link calls, return no feasible link. The old-row oracle had zero unknown states. Therefore no such fourteen-point cover exists. Together with the previous zero-through-seven defect exclusions this gives a native bound of at least 70 triples for any fourteen-point five-cover retaining at least 44 of the 52 PG triples, conditional on the earlier finite geometric bounds and classifications.

This is not an unrestricted fourteen-point extremal bound, a kernel-registered enumeration, an explicit limiting density, or a root proof.

## Reproduction
Compiler g++ (Debian 14.2.0-19) 14.2.0. Both compilations and completed executions exit 0:
```sh
g++ -O3 -std=c++17 w67_pg_eight_extend.cpp -o extend
./extend 13 100000 > w67_pg_eight_extend.stdout
g++ -O3 -std=c++17 w67_pg_eight_prefix.cpp -o eight
./eight 13 100000 > w67_pg_eight_prefix.stdout
```
| File | Git blob | SHA-256 |
| --- | --- | --- |
| w67_pg_eight_extend.cpp | 0ce9131b8f056f6c5d04ddb021ed2c7547f7badc | c5e1701e05769619944d7ba8f6e9f88ce6a6bf1e69bda34aad85376bc73d7d0f |
| w67_pg_eight_extend.stdout | d64dc7e388ec3deb35df0222735762f3c35847ca | 2aac414cd398b143d1ace64cb1f6730577469c80563c30a4a9c3f34818450ad5 |
| w67_pg_eight_prefix.cpp | d605c17cb190d806cf13f0624e79a1bfdabad283 | aea784e114f0deccc0bf976c06409408c63995a478964a8b9200ca4d3e99bae1 |
| w67_pg_eight_prefix.stdout | eec778531e231b2cb97485945a472935ee823d1a | 685b32d98de57a0523d4f5291855bfeb8ee20b1051d5198905b3bebf8ea04df6 |
