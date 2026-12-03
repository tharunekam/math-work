# A214294: signed balances and an exhaustive budget cover

Prepared 2026-12-03 for the assigned w10 research claim. This is an analysis and bounded-search receipt, **not a solution, an UNSAT certificate, or a Lean proof**.

## Scope and provenance

The board is the ordinary 35 by 35 grid with coordinates 0 through 34. All four orientations of the V-pentomino and all 4,356 legal placements are retained. Tiles may cross either central axis. A 242-tile packing would leave exactly 15 cells uncovered. The four 17 by 17 corner regions are separated by row 17 and column 17; that central cross has 69 cells.

The baseline and hole-pattern catalog come from lania980's [pinned 09:37 release](https://gist.github.com/lania980/856178980c492ca971b36582403e0028/495a5e2f373c278093b098f5fce14fea72b1bca0), locally preserved in `../source-audit/release-0937`. The independently audited `local-controls.json` has four two-hole corner patterns and 658 three-hole patterns. A control is one realization of a hole pattern; it does not enumerate all corner packings or all possible boundary interfaces. Catalog completeness depends on the release's separate exhaustive certificate, not on the positive controls alone.

The source already discusses the classification of additive V-tile colorings. The contribution here is an explicit integer-balance SAT strengthening of the release's residue-parity model, with exact encoding receipts. It is not a claim to a new coloring invariant.

## Four exact integer balances

For a finite cell set S, define

\[
 F_i(S)=\sum_{(r,c)\in S,\ r\equiv i\pmod3}(-1)^c,
 \qquad
 G_i(S)=\sum_{(r,c)\in S,\ c\equiv i\pmod3}(-1)^r.
\]

Let a V-tile occupy the union of a three-cell vertical arm and a three-cell horizontal arm meeting at an endpoint. Write `(a,b)` for the upper-left coordinate of its 3 by 3 bounding square. The vertical arm lies in column b or b+2, so its three cells contribute the same sign `(-1)^b`, once in each row-residue class. The horizontal arm lies in row a or a+2, and its alternating column sum is `(-1)^b`. Removing the doubly counted elbow subtracts precisely that same contribution in the horizontal arm's row class. Consequently

\[
 F_0(T)=F_1(T)=F_2(T)=(-1)^b.
\]

The transposed argument gives equality of the three G-values. Therefore all four components

\[
 D(S)=(F_0-F_2,\ F_1-F_2,\ G_0-G_2,\ G_1-G_2)(S)
\]

vanish on every tile. On the full board B, the row-residue class sizes are 12,12,11 and the alternating sum along any full row is 1, giving `F(B)=(12,12,11)` and the same result for G. For the hole set H of **any disjoint packing**,

\[
 \boxed{D(H)=D(B)=(1,1,1,1).}
\]

No hole-count, corner-budget, catalog, or symmetry assumption enters this argument. At 15 holes these equalities imply the older row/column-residue parity restrictions, but they contain stronger integer information.

## Exact CNF interface and checks

`signed_model.py` exposes `add_signed_stripes(clauses, hv, num) -> newnum`. The caller must provide the hole variables for all 1,225 board cells and the existing maximum variable number. The function appends clauses and returns the new maximum. It does not modify the source archive or impose any regional bound, fixed hole, or symmetry.

For each component, 403 cells have score +1 and 402 cells have score -1. Thus the target equality is encoded as

\[
 \sum_{p\in P}h_p+\sum_{n\in N}(1-h_n)=403.
\]

The implementation uses Boolean half-adders and full-adders with their complete defining clauses, reducing the 805 literals to a binary sum whose bits are fixed to 403. It adds 1,600 auxiliary variables and 11,175 clauses per component, or 6,400 variables and 44,700 clauses altogether. Signed input literals are interpreted directly; the negative terms are not replaced by unconstrained auxiliary variables.

The recorded checks cover every legal tile, the whole board, all 320 truth assignments for the signed gate cases, and 4,096 small counter input/target combinations. These are useful finite implementation checks. They do not establish the semantic bridge in Lean or certify any search result. The baseline C3333 CNF also independently matches the exact published parity model's SHA256, recorded in `manifest.json`.

## Five coarse budget families

The order below is `(NW, NE, SW, SE, X)`, where X is the number of cross holes. Using the release's separately proved corner bound of 2, adjacent-pair bound of 5, and total-corner bound of 12, a hypothetical 15-hole packing has 207 directed budget vectors, grouped into 40 D4 orbits. Corner totals of 13, 14, and 15 are included. They must not be discarded.

`coarse_families.py` independently enumerates the domain and emits `coarse-families.json`, including an explicit rotation/reflection witness for each of the 207 vectors. The classification is disjoint:

| Family | Characterization | Directed vectors | D4 orbits | Useful oriented aggregate |
|---|---|---:|---:|---|
| A | Two corners with 2 holes; they must be opposite | 36 | 10 | NW=SE=2; NE+SW+X=11 |
| B | Exactly one 2-hole corner and an adjacent 3-hole corner | 96 | 14 | NW=2, NE=3; SW+SE+X=10 |
| C | Exactly one 2-hole corner; the opposite corner has 3; adjacent corners have at least 4 | 24 | 4 | NW=2, SE=3; NE+SW+X=10 |
| D | Exactly one 2-hole corner and no 3-hole corner | 16 | 3 | NW=2; each other corner at least 4; X at most 1 |
| E | No 2-hole corner | 35 | 9 | NW=3; NE+SW+SE+X=12 |

For A, reflect if necessary to make NE at most SW. The value of NE is then 3, 4, or 5. Those subfamilies cover respectively four, four, and two budget orbits. The coordinator's existing NW=SE=2, NE at most 3, SW-plus-cross at most 8 model covers the first subfamily. The remaining aggregate bounds are NE=4 with SW+X=7, and NE=5 with SW+X=6. A single weaker model with two opposite 2-hole catalogs and at most 11 holes in the entire complement covers all ten orbits at once.

D contains only the representatives `(2,4,4,4,1)`, `(2,4,4,5,0)`, and `(2,4,5,4,0)`. B and C can each use two catalog-constrained corners and one joint complement bound instead of many exact cross budgets. E has at least one 3-hole corner because four corners of at least 4 holes would already exceed 15; orient that corner to NW.

The aggregate models can omit some classification lower bounds and thereby become weaker, overlapping searches. That is safe for proving UNSAT: a weaker model's refutation excludes every actual member. It must not be described as a disjoint geometric classification unless those omitted bounds are restored. The D4 action rotates or reflects the **whole** packing to choose a representative; it never requires a packing to be symmetric.

### Still simpler whole-root cover

Independently of the total-corner-at-least-12 result, four disjoint corners and 15 total holes force one corner to have at most 3 holes. Rotate that corner to NW. Subject to the separately established completeness of the at-most-3-hole catalog, the single model with that 662-pattern NW catalog and a global 15-hole bound covers every potential 242-tile packing. This is the coordinator's broader route. The five-family split is an optional search decomposition, not a prerequisite for that argument.

## Color compatibility is only a necessary condition

The 658 three-hole corner patterns have 219 distinct D-signatures. Three holes on the cross yield 52,394 position sets and 224 distinct signatures. For C3333X3, every one of those 224 cross signatures has at least one four-corner signature combination summing to the required `(1,1,1,1)`. Thus this coloring join alone rules out **no** cross signature. It does not construct compatible tiles: corner controls can have mutually incompatible boundary behavior even when their hole signatures add correctly.

The 224 cross signatures have 54 D4 orbits. Using these as branches is a legitimate full-packing symmetry reduction for the uniform C3333 budgets, but does not make any of the branches a solved packing problem. The rarest signature `(3,3,3,3)` still allows 84 cross-hole position sets and 3,473,890 compatible four-corner pattern tuples before geometry is enforced. The full details are in `C3333X3-signature-decomposition.json`.

## Bounded search results

| Assigned case | Model size | Wall time | Result | Conflicts |
|---|---|---:|---|---:|
| C3333X3 | 20,732 variables; 289,510 clauses | 120.04 seconds | UNKNOWN | 566,954 |
| Q38=(3,4,4,4,X0) | 19,418 variables; 284,038 clauses | 180.05 seconds | UNKNOWN | 1,196,936 |

Both use the exact full-board geometric baseline, original residue parity clauses, and the four full integer balances. No proof file was requested or produced. The matched baseline comparison was cancelled on the coordinator's instruction because existing UNKNOWN baseline runs already answered that question; no performance comparison is inferred from the cancelled run.

Machine-readable receipts are `C3333X3-stripes-result.json` and `Q38-stripes-result.json`. Large regenerable CNFs and raw logs are in `/tmp/w10-180210011b6a-packing/strategy`; small source code, exact hashes, and receipts remain in this directory for the coordinator to persist on the assigned research branch.

The full n=35 exclusion remains unresolved by this work. No claim of a disproof, award eligibility, or upstream acceptance follows from these experiments.

## Incremental whole-board selector search

The coordinator's `family_search.py --family one-small-corner` models the entire board with a global hole cap of 15 and an overlapping NW cap of 3. The global cap must not be replaced by NW at most 3 and complement at most 12: a two-hole NW corner may coexist with 13 holes outside it. Each of its 662 selector flags fixes the **entire** NW hole set, including every cell that is not a hole in that pattern.

`prepare_incremental.py` evaluates the exact generator segment with the one-small-corner arguments and compares the resulting CNF byte hash against the coordinator's existing file. This gives 31,885 variables and 493,697 clauses, SHA256 `1a3853593aa8cca858e42522a2eebff99962ae462f2359c4530451e5811ebece`. The resulting selector IDs are 24824 through 25485; their correspondence to catalog entries is recorded in `incremental-model.json`. Their IDs were obtained from the generator, not inferred from an assumed offset.

CaDiCaL 2.1.2's installed help documents incremental input with a `p inccnf` header, clauses followed by assumption cubes, a per-cube conflict budget, and a global wall-clock budget. Tiny local controls check that assumptions are cleared between cubes, a SAT cube stops the search, and an unfinished cube prevents an overall UNSAT conclusion even if a later cube is UNSAT. A separate negative control has a satisfiable base and two individually unsatisfiable, non-covering cubes; it confirms why the final incremental UNSAT line is insufficient without a cube-cover argument. Logs and observations are preserved in `incremental-controls/`.

Transposition `(r,c) -> (c,r)` fixes the NW region. It bijects the 4,356 placements by `(r,c,i,j) -> (c,r,j,i)`, preserves both hole caps, and swaps the first and last pairs of D-components. Every catalog pattern is paired with a distinct transposed pattern; there are 331 orbits and no fixed patterns. Thus every geometric solution or its transpose has a representative NW hole pattern. This is a symmetry of the solution space, not a requirement that the packing itself be symmetric. Auxiliary counter variables need not be permuted: they can be assigned afresh from the transposed geometric packing.

The unmodified full 662-cube input is retained separately. For the reduced search, `run_incremental.py` adds an explicit ordinary clause containing the 331 representative selector flags and then assumes one of those flags in each of its 331 cubes. This has two distinct justifications:

1. The geometric transpose argument shows that the additional representative clause preserves existence of a whole-board packing.
2. In the normalized CNF itself, the added clause gives a direct propositional cover by the listed cubes.

The assigned experiment began at 15:24:34 UTC on 2026-12-03 with a limit of 10,000 conflicts per cube and 300 seconds overall. Its input and normalized ordinary-CNF hashes are in `incremental-normalized-model.json`. The wrapper records each reported cube and distinguishes an unreported cube from a reported UNKNOWN. If a SAT witness appears, it independently reconstructs the selected tiles, checks board containment and pairwise nonoverlap, checks at least 242 tiles and the exact hole variables, and verifies the chosen corner catalog entry. No proof certificate is requested in this exploratory run; even a solver-reported UNSAT cube needs a separate certified replay before it could support a formal theorem.

The run finished after 300.049 seconds with overall **UNKNOWN**: 126 representatives reported UNKNOWN, 205 were unreported when the global limit ended the run, and no SAT or UNSAT cube was found. Therefore it closed zero cases. The final receipt is `incremental-331-c10000-t300-result.json`; the log SHA256 is `37c111990888c5fd0ffd3932a7824ceccd8359413d9a1852f1f6cc52748d6755`. No search remained running after this result.
