# A214294: exact interface experiments for the C3333X3 branch

## Status and scope

The last authorized experiment finished at 2026-12-03 16:43:09 UTC with **UNKNOWN**. It neither constructs a 242-tile packing of the 35 by 35 square nor excludes one. In particular, it does not settle the C3333X3 branch, the other regional budgets, or the full A214294 conjecture. No Lean proof or upstream acceptance follows from these experiments.

The branch under investigation has exactly three uncovered cells in each of the four outer 17 by 17 quadrants and three on the central row/column. The quadrants omit row 17 and column 17 in zero-based coordinates. A complete exclusion of this branch would still leave other 15-hole budgets. A 242-tile witness would settle the n=35 instance positively, not the all-n conjecture.

All solver outcomes, learned constraints, and source hashes are saved. The initial model is pinned by SHA-256 `b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de`.

## Exact physical interface

A V-pentomino is the five-cell set consisting of one full row and one full column of a 3 by 3 box, meeting at a corner. The square has 4,356 legal placements. Exactly 756 placements intersect the central row or column. These are the interface tile variables, numbered in the same order throughout the experiments.

The master model retains the complete five-cell footprints of all interface tiles, including cells on either side of the central cross. It enforces physical non-overlap, exact covering or holes on the cross, and exactly three cross holes. Each quadrant chooses exactly one of the 658 source three-hole patterns. A chosen pattern cannot overlap a selected interface tile.

The master imposes two additional necessary conditions on the residual part of every quadrant: its area is divisible by five and its four signed stripe sums vanish. These do not assert that the residual region can be tiled. The first interface solution illustrates the distinction: all its numerical constraints hold, but its residual regions contain isolated components of areas one and two.

The signed stripe conditions are an implementation of known additive coloring invariants, not a claimed new coloring theorem. For example, let F_i(S) be the sum of (-1)^c over cells (r,c) in S with r congruent to i modulo 3, and define G_i by transposing the coordinates. The vector D(S)=(F_0-F_2,F_1-F_2,G_0-G_2,G_1-G_2) is zero on every V tile. For the complete 35-square it equals (1,1,1,1). The full-board hole condition and the per-quadrant interface balances follow by additivity.

## Closed-component cuts

For a residual component S in a quadrant, a cut is justified only after checking its entire boundary in the full board. Every in-board neighboring cell outside S must already be occupied by a fixed selected tile disjoint from S or be a fixed hole. The central-cross boundary is included. Since every V tile is connected, any tile meeting S must then remain in S unless a recorded blocker changes.

When closure uses a hole of the chosen corner pattern, the necessary clause is the disjunction of the negations of that pattern flag and all recorded tile/cross-hole blockers. Keeping them all true would force the non-tileable component to remain compulsory and closed.

When closure is independent of the corner pattern, all 658 alternative patterns are considered. An alternative H is retained only if the area of S minus H is divisible by five and its signed stripe vector is zero. The stronger clause is the disjunction of the retained pattern flags and the negations of the fixed boundary blockers. These are necessary tests only; an admitted alternative need not tile.

An independent audit checked the original eleven complete boundaries against every legal full-board tile, then replayed all 2,239 cuts from the first component-only run with 962,654 catalog checks. The later runs use the same cut generator and preserve each new cut's certificate. See `source-audit/COMPONENT_CUTS_AUDIT.md` and its receipt for the independently audited scope.

One compact geometric consequence is the frame lemma. Two V tiles can form the entire boundary of a 3 by 4 or 4 by 3 rectangle. Its two interior cells must be holes: a connected five-cell tile cannot fit inside or cross the occupied boundary. If this pocket lies in a quadrant outside its outer 9 by 9 corner, the separately replayed corner bound of two holes forces at least four quadrant holes. The reusable helper `frame_cuts.py` adds the corresponding conditional clauses with exact placement mappings. This is a small geometric observation, not a claim of mathematical novelty.

## Exact quadrant checks and shorter clauses

The parent-owned exact quadrant oracle adds all 900 placements wholly inside a quadrant, its 252 incident interface placements, and exact coverage of all 289 quadrant cells. It uses the same 658 three-hole patterns. Its private variables are local to that oracle. A candidate interface fixes the signs of the 252 shared tile variables and its selected pattern flag.

An UNSAT assumption core yields a necessary clause over the shared variables. Every original core inserted by the two oracle runs was independently replayed with MiniSat22 after CaDiCaL300 reported UNSAT. This is a computational cross-check, not a Lean kernel certificate. UNKNOWN results never yield a cut.

The reusable `blocker_lifting.py` shortens these clauses by explicit propositional resolution. A positive tile literal v in a learned clause arose from an assumption that tile v is absent. If a selected tile b overlaps it, the master contains the physical conflict clause not-v or not-b. Resolving on v replaces it by not-b. A true cross-hole blocker gives the same conflict by resolving the recorded tile-to-covered-cell and covered-cell-to-not-hole clauses. Every step records the precise base clause indices and intersection cell.

For 780 saved cores, this transformation reduced the median clause length from 14 to 5; 777 became strictly shorter and none grew. In the final run, 960 new cores were lifted, with median length 16.5 before and 5 after; 941 became strictly shorter and 19 retained their length. All 960 lifted clauses contain only negative literals. A separate agent supplied 312 independently checked stronger cores, which were also hash-verified and incorporated.

These cores retain their exact-three-hole regional premise. A core with no selected-pattern literal is still conditional on the entire three-hole catalog. To lift such a clause to a model allowing arbitrary quadrant budgets, the guard must permit every count other than three, for example not-(q >= 3) or (q >= 4). The weaker guard q >= 4 alone would incorrectly exclude two-hole quadrants. The resolution transformation itself introduces no additional budget assumption.

All new clauses are transported through the eight symmetries of the square using the separately audited `interface_symmetry.py`. It maps physical tiles, corner-pattern flags, and cross-hole variables with signs preserved; it never transports private counter variables.

## Completed bounded runs

| Experiment | Seconds | Result | Candidate interfaces | Added necessary clauses |
|---|---:|---|---:|---:|
| Initial interface solve | 2.282 | SAT relaxation only | 1 | 0 |
| Closed components | 140.301 | First component-clean interface | 226 | 2,239 parent cuts |
| Exact quadrant cores and D4 | 450.235 | UNKNOWN | 196 new | 25,856 distinct clauses |
| Shortened cores, preserved learning, and D4 | 601.173 | UNKNOWN | 240 new | 56,472 total distinct clauses |

The component-clean interface failed all four exact quadrant extension checks. The second phase rejected all 784 quadrant extensions from its 196 candidates; it also independently replayed four initial cores. The final phase rejected all 960 quadrant extensions from its 240 candidates, with 964 independent UNSAT replays including four initial cores. These many local rejections do not establish exhaustion of the master search.

The final master used 7,241,927 conflicts, 21,115,605 decisions, and 1,829,882,555 propagations. Exact quadrant checks were inexpensive compared with finding the next interface: for example, the last saved quadrant call took about 0.000423 seconds. The short clauses did not eliminate the master bottleneck within the assigned bound. These timings are observations under concurrent work, not a controlled speed comparison.

## Replay and handoff

The final result is `lazy-oracle-v3-results/result.json`; the loop source hash is `c74280c707ae7cd224843fdb1707cf7aa54bd424f3b99bb5b654d605344ba143`.

The final run bootstraps the 25,856 clauses from the previous stage and logs only its newly added clauses. A replay must load **both** stage-two and stage-three clause logs. Treating the stage-three log as a complete 56,472-clause log would be incorrect.

| Artifact | SHA-256 |
|---|---|
| Previous complete clause log | `84cccdef1fb918462a1b4bd9aa9e1cd2e2bbdd3a4958668cddcc4168dce4ba93` |
| Previous parent log | `d419e75807e3d1f9169e57c17161daed814c1f2cbf37a6c654000dc030e40f52` |
| Final new-clause log | `4b729ff431f7318d96d11dbffcd2f352a75a0edc037b7d10c2850571a058f73b` |
| Final parent log | `8dd008e1be651069c8076b11d4fe79a0686706c5739af3c6596092b3ef9885d7` |
| Saved resolution-lifted cores | `87fea2d450bb28bea076e276ccdcfcba6ef0eea7e261376e5ec06f929a732874` |
| Independently strengthened cores | `40514c018872781b0e0935e23791b3f5bcdd5d4c2b6bf28b3e9f369673a5d5af` |

Every candidate, exact core, component certificate, resolution step, and D4 image remains available. A checkpoint archive and its file manifest preserve the substantive experimental record. No further C3333 solver was launched after this bounded run. The parent's separately owned all-budget model and the sibling's exact boundary-profile investigation are distinct research directions.
