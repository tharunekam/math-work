# A214294, side 35: pinned source and budget audit

## Retrieved releases

Both Git HEADs exactly match the requested immutable revisions.

| Release | Local directory | Commit |
| --- | --- | --- |
| 09:37, twelve quadrant holes | release-0937 | 495a5e2f373c278093b098f5fce14fea72b1bca0 |
| 08:50, eleven quadrant holes | release-0850 | 31c40730295d071255ce54ac42f055eb58896127 |

Sources:

- https://gist.github.com/lania980/856178980c492ca971b36582403e0028/495a5e2f373c278093b098f5fce14fea72b1bca0
- https://gist.github.com/lania980/99df2a1600a8f2ee1d08107f7c9308e7/31c40730295d071255ce54ac42f055eb58896127

All work in this audit is under /workspace/scratch/180210011b6a/packing35/source-audit. No remote write, claim, new full-board discovery search, or Lean compilation was performed. The initial source audit used no solver. Subsequent dependency-only replays are recorded below.

The machine receipt source-audit-receipt.json records every tracked file's bytes and SHA-256, exact revisions, positive-control checks, and the six regenerated CNF hashes.

## What is actually included

The 09:37 gist supplies 22 tracked text files, including:

- prior_model.py: all physical V placements in the 35-square and ordinary exact-cover encoding.
- endpoint.py: quadrant definitions, four exact two-hole corner patterns, and symmetry reduction of endpoint pairs.
- system_geometry.py: joint quadrant models, corner catalog clauses, optional full cross, and six residue-parity equations.
- project-three.mjs: exhaustive corner-hole projection generator.
- local-controls.json: all 662 supplied corner witnesses, with their ordered hole sets.
- global-controls.json: two explicit ordinary 241-tile boards.
- prior-controls.json: earlier corner/edge witnesses.
- audit.py: independent footprint enumeration and clause/coordinate audit.
- check_lrat.mjs: positive-hint text LRAT/RUP checker.
- fixed-hashes.json: six input CNF hashes and six trimmed proof hashes.
- regenerate.py, replay.py, trim.py: certificate regeneration and verification.
- frontier.py and frontier.log: ten bounded, unresolved exactly-twelve-quadrant-hole experiments.

The 08:50 gist supplies 12 tracked text files, including the preceding encoder, controls, four proof references, regeneration script, and bounded-search configuration.

**Neither Git release contains compressed LRAT proofs, CNF files, or the quoted 16-entry offline archive.** The older README gives archive SHA-256 208194c07ab6877182d96f31992cd6c3796a4b879eeb5a82e0fcd5f6ba0fc3e4, but those archive bytes are not in the release. That hash was not independently verified. The source packages can regenerate certificates; a successful clone is not a certificate replay.

## Verified during this audit

All 662 supplied corner witnesses passed the release's coordinate audit: four have two holes and 658 have three. Every V has five cells, remains within the permitted 19-square footprint, meets the required 17-square, and is disjoint from the other Vs. The two old edge controls and both full 241-piece boards also passed geometric checks. The two full boards have quadrant hole vectors (3,5,4,6) and (4,6,3,5), with two central-cross holes each.

The omitted projections-17.json was reconstructed without running a search: take the first component of each local-controls.json record, preserving order, and serialize compact JSON. Its path is:

    release-0937/projections-17.json

Codes are 64*row+column. The resulting ordered table reproduces all six published CNF SHA-256 values. The audit independently checked the generated candidate footprints, cell coverage and exclusion clauses, counters, fixed patterns, and catalog clauses in memory:

| Model | Variables | Clauses | Physical placements |
| --- | ---: | ---: | ---: |
| corner9-proof | 482 | 13,585 | 320 |
| depth12-proof | 2,820 | 76,496 | 1,584 |
| catalog-proof | 2,308 | 56,519 | 1,152 |
| A0-proof | 10,661 | 230,265 | 4,352 |
| A2-proof | 10,661 | 230,265 | 4,352 |
| B-proof | 9,353 | 226,044 | 4,352 |

Positive witnesses establish that listed patterns are realizable. They do not alone establish catalog exhaustiveness. The catalog-proof and other five dependency certificates have subsequently been regenerated and independently replayed, as recorded below. Lean semantic and kernel validation remain separate obligations.

An additional exact baseline comparison for the strategy worker matched the original system_geometry.problem('C','parity'): 14,332 variables, 244,810 clauses, SHA-256 025d7eec3abcc93639bb30340a562afdf56332f24815c66b898b033f93924f7b. This was an in-memory encoding comparison, with no solver run.

## Geometry and scope

The board is indexed 0 through 34. The central cross is row 17 union column 17, comprising 69 cells. The four quadrants are 17 by 17, in NW, NE, SW, SE order. Every V orientation is admitted. Pieces may cross either or both central counting lines.

In the open-cross models, the encoder keeps every legal tile meeting a quadrant and enforces collisions on all five cells, including cross cells. It omits only the four tiles lying entirely in the cross, which do not affect quadrant coverage. In the full-cross models all 4,356 legal placements and every board cell participate.

The four two-hole patterns in local row/column coordinates are:

- P0: {(2,3),(3,0)}
- P1: {(0,3),(3,2)}
- P2: {(0,0),(0,2)}
- P3: {(0,0),(2,0)}

Transpose swaps P0/P1 and P2/P3. Reflection to quadrant q maps local (r,c) to (34-r,c) on the bottom and to (r,34-c) on the right.

Coordinate formats differ across files. prior_model.py placements use bounding-box row, bounding-box column, then row/column corner offsets in {0,2}. local-controls.json uses elbow x,y and arm directions hx,hy in {-1,1}. global-controls.json uses bounding-box center row,column and signed corner directions. Do not feed these tuple formats into one another without conversion.

## The five unresolved twelve-hole classes

The latest source names these representatives:

| Name | NW, NE, SW, SE | Cross holes for a fifteen-hole board |
| --- | --- | ---: |
| C | 3,3,3,3 | 3 |
| F | 2,3,3,4 | 3 |
| G | 2,4,3,3 | 3 |
| J | 2,3,5,2 | 3 |
| K | 2,4,4,2 | 3 |

The source ran each once with an unconstrained central cross and once with full-board coverage, a cross cap of three, and parity constraints. All ten runs returned UNKNOWN near 100,000 conflicts. These are not negative results.

The parity mode only fixes hole-count parity within each row residue and column residue modulo three: even, even, odd. It does not impose the four exact integer signed-stripe equations now assigned to the strategy worker.

## Independent complete budget enumeration

The standalone enumerate_budgets.py uses coordinate-generated D4 permutations, independently of the author's orbit function. It starts with all weak compositions of seven excess holes above the four two-hole minima, applies the adjacent-corner inequalities and the twelve-hole quadrant bound, and verifies that the resulting orbits partition all remaining directed budgets.

Reproduce without a SAT solver:

    python3 -B /workspace/scratch/180210011b6a/packing35/source-audit/enumerate_budgets.py

The complete output is budget-orbits.json, including every directed member of every orbit.

| Quadrant holes | Cross holes | Directed vectors | D4 orbits |
| ---: | ---: | ---: | ---: |
| 12 | 3 | 19 | 5 |
| 13 | 2 | 36 | 7 |
| 14 | 1 | 60 | 12 |
| 15 | 0 | 92 | 16 |
| Total | | 207 | 40 |

The enumeration assumes the published geometric inequalities; it certifies integer bookkeeping, not those inequalities. D4 acts on budget descriptions only. It does not require an arrangement itself to be rotation- or reflection-invariant.

Our canonical representative for published G is (2,3,4,3), equivalent by transpose to its displayed (2,4,3,3). The scout's C is Q04. Root's (4,4,4,3;X=0) belongs to Q38, whose canonical representative is (3,4,4,4;X=0).

## Complementary non-C priorities

The following is a search-order heuristic, not a feasibility or impossibility claim.

The family with NW=SE=2 and NE=3 is attractive because two complete corner catalogs contain only four patterns each, and the NE three-hole catalog is also available. It includes four residual orbits:

- Q02 / J: (2,3,5,2; X=3).
- Q08: (2,3,6,2; X=2).
- Q16: (2,3,7,2; X=1).
- Q29: (2,3,8,2; X=0).

These four can be covered together by exact NW2, NE3, SE2 and a joint SW-union-cross hole cap of eight. This is a relaxation containing every fifteen-hole board in the family; a refutation would cover all four budgets. It remains unrestricted in tile orientations and central-line crossings. The earlier B model only refuted SW<=4 with a free cross, so it does not settle this family.

For fixed opposite two-hole corners, the anti-diagonal reflection maps the ordered pattern pair (i,j) to (T[j],T[i]), T=(1,0,3,2), leaving the NE and SW regions in place. This reduces 16 directed pattern pairs to ten safe representatives. It is a symmetry reduction of a search partition, not a symmetry condition on packings.

A second analogous family has NW=SE=2 and NE=4, with SW-union-cross cap seven: Q03, Q10, Q19, Q33. It lacks the three-hole NE catalog and may be less constrained. These suggestions do not supersede the root/scout solver assignments.

## Reproduction commands and certificate limits

To reproduce the original six certificates, use a separate working copy of release-0937 and CaDiCaL 2.1.2:

    cd /path/to/working-copy-of-release-0937
    python3 -B regenerate.py /path/to/cadical

The script reruns the corner enumerator, reconstructs six CNFs, uses seed zero and a 350,000 conflict cap, emits ASCII LRAT, trims unused derivations, checks exact hashes, and replays all six proofs through the empty clause. It needs Python 3.11+ and Node.js. The retained derivation counts are 258, 10,415, 21,705, 138,536, 174,171, and 156,369.

For the earlier four-certificate release:

    cd /path/to/working-copy-of-release-0850
    python3 -B generate_certificates.py /path/to/cadical

Do not invoke frontier.py merely to repeat the ten recorded UNKNOWN cases. Its names, modes, budgets, and exact prior results are already in frontier.log.

A Python/Node LRAT replay is still not a Lean-kernel proof. A final result must connect the physical encoding and refutation to the registered IsPacking definition and its supremum. To disprove the root via side 35, exclude every 242-tile arrangement, equivalently every exact fifteen-hole board. Any packing with more than 242 tiles has a 242-tile subpacking, so excluding exactly 242 suffices for the upper bound 241. Proving a lower value for a symmetry-restricted or seed-restricted family is insufficient.

## Subsequent dependency replay and structural classification

The catalog-only replay passed with exactly the published CNF and trimmed proof hashes,21,705 retained RUP additions, and an independently verified empty clause. See catalog-replay-receipt.json and replay_catalog_only.py. The662 positive corner controls were verified against the same catalog bytes.

All five remaining dependency replays also passed sequentially using CaDiCaL2.1.2,seed0,a350,000-conflict cap and a300-second wall limit per solver. Each matched the published CNF and proof hashes, and the independent JS checker verified its empty clause. Retained RUP counts were corner9:258,depth12:10,415,A0:138,536,A2:174,171,B:156,369. See remaining-lemmas-replay-receipt.json and replay_remaining_lemmas.py. These are replays of published results, not newly discovered bounds.

Large regenerated certificates remain under /tmp/w10-180210011b6a-packing/catalog-replay and /tmp/w10-180210011b6a-packing/remaining-0937-replay. The cloned gists themselves still omit those certificate bytes.

The new finite catalog classification is recorded in STRUCTURAL_LEMMA.md, corner-macrofamilies.json and corner-macrofamilies-receipt.json. It reduces the331 transpose representatives to macro families of100,151 and80. The core-free family has an exact73-cell hole support and216 forced-covered cells. This supports a compact search partition; it does not settle the full35-square target.
