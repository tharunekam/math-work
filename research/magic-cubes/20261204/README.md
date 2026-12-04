# Nine distinct positive cubes: research checkpoint 4

**The full target remains unsolved in this work.** We have no nine-positive-distinct witness, no unrestricted impossibility proof, no root Lean acceptance, no root submission, and no upstream landing for this target. The auxiliary theorems below are complete within their stated scope; none is a solution of the original problem.

Exact target: `MagicSquares.exists_semi_magic_square_cubes`. Find a 3×3 array of nine globally distinct positive integer cubes whose three row sums and three column sums agree, or prove impossibility. Diagonals are unrestricted.

## Claim, evidence and continuation

- Public claim: https://github.com/tharunekam/math-work/issues/57
- Site target: https://lefttosolve.com/p/MagicSquares.exists_semi_magic_square_cubes
- Owned research branch: `research/math-fleet/cube-square-20261204` in `tharunekam/math-work`.
- Public notes: 1163361 (claim), 1165810 (singular case), 1170726 (rank-one family obstruction).
- `CHECKPOINT.json` records the exact files, byte lengths and SHA-256 hashes.
- `STATE.json` records actual completion and run ownership. `CHECKER_STATUS.json` distinguishes ordinary mathematics and external computations from an official Lean receipt.
- `CONTINUATION.md` supplies the precise next research directions and acceptance path. A dedicated hourly continuation task is enabled, with its first scheduled check at December 3, 2026, 9:15 p.m. America/Chicago. It checks live ownership before beginning work and does not duplicate the other sessions.

The historical €1,000 and champagne offer is Main Enigma 3 in https://plus.maths.org/os/latestnews/may-aug10/magic/index . Present payment terms have not been reconfirmed. Boyer's source statement is also at https://www.primepuzzles.net/puzzles/puzz_412.htm .

This branch preserves the separate w06/MSE69180 run and all other claims. The previously complete MO485909 proof remains in its existing signed publisher lane. Both of its exact file receipts were still queued, with no rejection or landing recorded, at the 2026-12-04 02:07 UTC read. That is separate from this unsolved cube problem; no competing submission was made.

## Exact construction criterion

An additive grid of rational cubes `r[i,j]^3=A[i]+B[j]` gives a semi-magic square by reindexing

    m[i,j] = r[i+j,i+2*j]^3

with indices modulo 3. The inverse transformation gives an additive grid from every 3×3 semi-magic square. Clear all root denominators to obtain integer cubes. Sorting the two offset sets and dividing by the positive minimum normalizes the corner root to 1.

Another exact formulation uses `S_D={l>0 rational : l^3+D is a rational cube}` for positive cube-free D. We need three members of S_D whose common positive rational multiple belongs to S_E, with different nonzero shifts and nine distinct resulting roots. D may equal E when the scale is not one. The exact conversion and its tests are in `structure/homothetic-results.md`.

A specific sufficient construction asks for five positive rational cubes

    C_i^3=A+B t^(3i),   i=0,...,4,   A,B>0, t>1.

Then the nine roots `t^j C_(i+2-j)` have additive cubes `A t^(3j)+B t^(3i+6)`. Avoid the seven collision ratios in `global/reciprocal_gluing.md`. The positive-coefficient formulation corresponds to marking the extreme diagonal pair in its originating rectangle. Marking the inner pair gives opposite coefficient signs; that case is not silently included in the positive-coefficient theorems.

## Strongest completed mathematical results

### Necessary condition on every hypothetical full grid

Choose a normalized axis root r of maximal rational height among the four axis roots. On `X^3+Y^3=r^3-1`, the pivot `(r,-1)` and both opposite-axis neighbors cannot lie in a cyclic subgroup whose pivot index is one, two or three. Consequently the rational elliptic curve must have rank at least two, or its rank-one full-group pivot must be at least four times a generator, up to sign.

The canonical-height estimate gives `n^2<=2k^2+4` for smaller-height neighbors. The k=1 case uses exact doubling formulas; k=2 uses a strict rational-function inequality. For k=3, local gcd bounds and real polynomial bounds force the generator's height to at most eight, followed by an exact complete census. The independent review reconstructs the group maps directly, checks both projective p-adic charts, and substitutes separate real estimates for the original Bernstein bounds. This is an unbounded necessary condition on the full target, not a nonexistence theorem. See `global/full_grid_obstructions.md` and the independent `algebra/full_grid_index_audit.*` records.

### The singular auxiliary equation is completely solved

The only rational pair satisfying `(t^3+2)(10-q^3)=27` is `(1,1)`. With `r=tq`, its quadratic discriminant gives `Y^2=r^6+94r^3+49`. The official public Magma 2.30-1 calculator proved the full Jacobian group `Z/3 × Z/3 × Z`; both proof flags were true. Chabauty and a separate complete point routine agree on exactly the finite points `(0,±7),(1,±12)` and two points at infinity. Simple valuations exclude all lifts except t=q=1.

This closes the entire singular `z=-1/3` fiber of one reflected-chord construction. The exact inputs, unedited responses, hashes, derivation and independent audit are in `root/singular-*` and `structure/independent-singular-review.md`. **This is external computer-assisted mathematics, not Lean kernel verification.**

### Rational families must leave several simple classes

For a nonconstant rational weight v(s), put `D=v(1-v)` and `E'_D:Y^2=X^3+16D^2`. The pivot and any two distinct compatible column points must generate free rank at least two over Q(s), including after a parameter change adds division points. The proof uses primitive Eisenstein torsion and four hand-checked exceptional pairs. Independent derivations agree; no finite computation is required. Originally admissible universal multiples need a cubic cover of genus at least seven. Isolated rational weights remain possible. See `elliptic/rank-one-family-obstruction.md` and `algebra/rank_one_rational_families.md`.

For degree-two weights, a Galois-module bound excludes the generic case where all three fibers above 0,1,infinity remain irreducible over Q(sqrt(-3)). A special quadratic weight has an exact saturated rank-two basis. It admits no third independent section whose ordinate is still degree two, and every nonpivot column in any compatible pair has degree at least eight. These statements have a fresh independent audit, including isogenies divisible by three, every ramified/infinite valuation, and the affine automorphism argument. See `elliptic/quadratic-weight.md`, `elliptic/three-quadratic-sections.md`, `elliptic/quadratic-weight-degree-five.md`, and `review/quadratic-audit.md`.

For a fixed positive taxicab rectangle whose two axis-gap cube classes differ, a nondegenerate varying completion cannot be parametrized by a curve of genus at most two. The proof excludes congruent full prime-torsion modules in the two elliptic isogeny classes and the required genus-two gluing. Equal gap classes and isolated rational completions remain open. See `algebra/unequal_gap_low_genus.md`.

### Complete height exclusions for the five-cube construction

The reciprocal construction has no nondegenerate section over its natural rational parameter: both generic Mordell–Weil groups are fully determined and an exact Lattès-map argument closes every pair of multiples. This leaves rational specializations and new sections after base change.

For 18 explicitly listed rank-one numerical ratios, exact height bounds, generator saturation and a separate rational group implementation exclude positive-coefficient four-term progressions, hence five terms, at every root height. One pivot, t=5/4, was twice a generator; the corrected full generator is included and independently checked.

A uniform argument across all rational ratios excludes a positive-coefficient five-term progression whose relevant points lie in a cyclic group with pivot index at most six. All 548 exact polynomial equations have independent byte-for-byte reproduction. This broader conclusion is for five terms, not every four-term progression. Higher-rank groups and larger pivot indices remain open. See `global/rank_one_progressions.md` and `algebra/reciprocal_height_audit.md`.

## Selected finite searches, with scope retained

| Construction | Exact tested range | Outcome |
|---|---|---|
| Normalized axis graph | 2,736,187 fractions of height ≤3000; inner roots unrestricted | 5,231 exact edges, no four-cycle; all edges independently checked |
| Positive homothetic-root libraries | 615,660 roots on 80,225 twists; 306,405,059 pair records | 1,206 six-root cores, no full grid |
| Weighted gap-999 full admissible kernel | 1,632,240,801 vectors in [-100,100]^4, 42 good primes | Pivot and two input columns only |
| Complementary gap-999 projection | 76,235,043 vectors, all torsion shifts | Infinity and two input columns only |
| Positive 1729 core, both full rank-two axes | 1,632,240,801 product vectors | 242,397 identities/repeated-axis cases; every other vector locally excluded |
| Equal-gap-class positive cores | 18,255,583 pairs, fourth root unrestricted | No complete positive equal-class rectangle |
| Specified reflected-chord specializations | 34,897,720 points up to sign on 21 saturated bases | Degenerate U=1 preimages only |

The H200 graph was separately exhausted without the modular filter: all 74,792,565 pairs agree. Full saturation removes missing subgroup classes; it does not make a bounded coefficient box exhaustive. The first weighted subgroup missed two admissible cosets; the complete-kernel rerun supersedes it. A separate local sieve initially missed finite covariant images of projective source points at infinity; it was corrected, fully rerun and independently reviewed.

The new moving two-gap elimination covers unbounded rational generator parameters but a specified finite set of point indices and a particular choice of common seed. Its exact coverage and current independent-review status are stated in `global/full_grid_obstructions.md`. It must not be treated as a full classification of all rational points.

## Methods that do not currently close the remaining cases

For each of 55 documented positive fixed-gap seeds, the genus-ten Jacobian has rank at least ten by independent reductions on seven quotient factors. For any positive distinct rectangle at fixed cross-ratio, all four elliptic factors of its genus-four curve have positive rank. Thus ordinary rank-less-than-genus Chabauty does not apply to those fibers. These results obstruct that particular method, not the existence of a rational point. Failed or timed-out external computations are not negative mathematical results.

## Reproduction and publication standard

This tree contains original programs, selected exact inputs, raw successful outputs, complete ordinary proofs and independent reviews. Executables, downloaded runtimes, full third-party papers, large reproducible intermediate tables and private desk tokens are excluded. Topic files give exact commands and input reconstruction.

Tools used include Python 3 with Fraction/SymPy/NumPy; C++17/20, GMP and OpenMP; PARI/GP 2.17.2; eclib 20250122; and the official public Magma 2.30-1 calculator. Reproduction should preserve all poles, bad-reduction sentinels, exceptional cosets, sign choices and projective endpoints documented in the sources.

A future witness must pass exact positivity, all nine distinctness conditions, denominator clearing, reindexing and all six line sums. Then the unchanged pinned official Lean checker must accept the full source-faithful target. Only that exact checked solution should enter a clean upstream submission, with duplicate/priority checks and actual landing verification. No ordinary auxiliary theorem or finite search is substituted for that final standard.
