# Two-hole extension of the 312 retained tile cores

All 312 previously checked, pattern-free three-hole cores also exclude each of
the four exact two-hole patterns in their own quadrant. The bounded batch
finished in 3.65 seconds (3.78 seconds including its supervisor). All 1,248
primary queries returned UNSAT, and all 1,248 independent MiniSat22 replays
returned UNSAT. There were no SAT, UNKNOWN, or timeout results.

`ready-clauses.jsonl` contains the resulting 312 conditional clauses. Its
SHA-256 is `9d0b95b1979b5df4f4997f25ca0b4c398778d31fe72b286e3ad156f82552220f`.
`result.json` has SHA-256
`542c080ee4332e89eb1b539e6fe5b1ec6d084012d0793fe5e411bf99e9c8dc91`.
`attempts.jsonl` retains every original partial tile core, all 289 signed hole
assumptions for each case, solver statuses, and both solvers' returned cores.

## Exact strengthening

For a source tile core K, the exported clause is

    (quadrant hole count >= 4) OR (the negation of the conjunction K).

The positive count guard is `model["quadrant_count_bits"][q][3]`. The source
tile clause is unchanged, and tile IDs 1 through 756 agree exactly between
the original and general models. The current target general-master CNF hash
is `3c2ab106f11f8b85348baca2bc6db374bfb534bf772df52841b79d5d8e9da2bb`.

| Quadrant | Ready clauses | Positive >=4 guard |
|---|---:|---:|
| NW, q0 | 74 | 3723 |
| NE, q1 | 73 | 5152 |
| SW, q2 | 94 | 6581 |
| SE, q3 | 71 | 8010 |

These guards are tied to the recorded target model. A different variable map
must translate the semantic quadrant threshold rather than reuse an integer
without checking it. Any symmetry transport must transform both the tile
clause and its quadrant count guard.

## What was actually queried

The batch used `GeneralQuadrantOracle._build(q)`, consisting only of the
252 interface placements meeting q, the 900 private placements wholly inside
q, and exact coverage of q by a selected tile or its actual hole variable.
Every quadrant CNF has 21,827 declared variables and 51,023 clauses.

Each assumption set contains precisely the retained partial tile core plus
one literal for every one of q's 289 hole variables. Exactly two hole literals
are positive. The four source catalog indices are 26, 27, 230, and 231.
All interface tiles absent from the retained partial core remain free.
There are no pattern selectors, profile-blocking clauses, master clauses,
global hole counts, other quadrant requirements, or full boundary assignments
in either solver's base CNF or assumptions.

Sixteen supplied physical witnesses, covering all four two-hole patterns in
all four quadrants, passed direct independent coordinate, disjointness,
coverage, and CNF checks. This confirms that none of the fixed-hole base
problems was accidentally inconsistent. Full original source hashes were
checked again after the run; all remained unchanged.

The four exact geometry CNF SHA-256 values are:

| q | SHA-256 |
|---|---|
| 0 | `5cdf8e7df1cecb2d7d1b40b58f50bd4e93c4504849e63e0471d8b78635a06928` |
| 1 | `a1687aa51ea231af77ebbdb693a09fb042ce9f9d05e080f1cf3bb1791e63d5de` |
| 2 | `45671ff5d790a07fdc96545e89737742fc1ed83c7c20ada6aa36bcfbbafb15a0` |
| 3 | `a4ff5394e81b5e7c62ed0378e452146c6290cf09d94e94181a28f5b9af1f68c4` |

## Prerequisite chain

1. The independently replayed corner9 result excludes zero or one hole in
   an outer 17-square corner, since its outer 9-square is a subset.
2. Catalog completeness restricts any corner with two or three holes to the
   four two-hole or 658 three-hole sets, respectively.
3. The archived source-core check excludes all 658 three-hole sets under K.
4. This batch excludes each of the four two-hole sets under the same K.
5. Therefore a physical corner satisfying K must have at least four holes.

The exact prerequisite receipt hashes and source paths are embedded in every
ready row and in `result.json`. The catalog CNF hash is
`7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839`;
the corner9 CNF hash is
`10549d99ee8ec8125776c842fd728202fc1792b1b194df9759b035fbd15beb08`.
The source core file hash is
`40514c018872781b0e0935e23791b3f5bcdd5d4c2b6bf28b3e9f369673a5d5af`.

## Limits and ownership

All returned cores from both solvers retained at least one hole literal; this
run supplies no reason to remove the >=4 guard entirely. No full-board solver
was launched, no running search was changed, and no Lean file was edited.
CaDiCaL300 and MiniSat22 came from the isolated official PySAT 1.9.dev25
installation. Each call had a 5,000-conflict bound and the worker a 110-second
budget, with a hard supervisor below 120 seconds.

The new UNSAT results are independently replayed computational research,
not LRAT or Lean-kernel proof certificates. The complete A214294 root is
still unresolved by this batch, and `full_root_accepted` remains false.
