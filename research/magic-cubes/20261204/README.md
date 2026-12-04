# Nine distinct positive cubes: research checkpoint 15

**The full target remains unsolved in this work.** We have no nine-positive-distinct witness, no unrestricted impossibility proof, no root Lean acceptance, no root submission, and no upstream landing for this target. The auxiliary theorems below are complete within their stated scope; none is a solution of the original problem.

Exact target: `MagicSquares.exists_semi_magic_square_cubes`. Find a 3×3 array of nine globally distinct positive integer cubes whose three row sums and three column sums agree, or prove impossibility. Diagonals are unrestricted.

## Claim, evidence and continuation

- Public claim: https://github.com/tharunekam/math-work/issues/57
- Site target: https://lefttosolve.com/p/MagicSquares.exists_semi_magic_square_cubes
- Owned research branch: `research/math-fleet/cube-square-20261204` in `tharunekam/math-work`.
- Public notes: 1163361 (claim), 1165810 (singular case), 1170726 (rank-one family obstruction), 1176372 (checkpoint-4 necessary conditions).
- `CHECKPOINT.json` records the exact files, byte lengths and SHA-256 hashes.
- `STATE.json` records actual completion and run ownership. `CHECKER_STATUS.json` distinguishes ordinary mathematics and external computations from an official Lean receipt.
- `CONTINUATION.md` supplies the precise next research directions and acceptance path. A dedicated hourly continuation task is enabled, with its first scheduled check at December 3, 2026, 9:15 p.m. America/Chicago. It checks live ownership before beginning work and does not duplicate the other sessions.

The historical €1,000 and champagne offer is Main Enigma 3 in https://plus.maths.org/os/latestnews/may-aug10/magic/index . Present payment terms have not been reconfirmed. Boyer's source statement is also at https://www.primepuzzles.net/puzzles/puzz_412.htm .

This branch preserves the separate w06/MSE69180 run and all other claims. The previously complete MO485909 proof remains in its existing signed publisher lane. Both of its exact file receipts were still queued, with no rejection or landing recorded, at the 2026-12-04 04:15 UTC read. That is separate from this unsolved cube problem; no competing submission was made.

## Checkpoint 15: coupled projective tests and rational reconstruction

The exact root problem is UNSOLVED. The previous iteration had released
w14; the authorized immediate continuation rechecked claims, resumed
the same lane with a compare-and-swap, performed new mathematical work,
and is now RESUMABLE again. No root checker, submission or merge exists.

The full rank-7/9/10 rational groups yield a coupled projective-ratio
test, including the elliptic origin and all homogeneous zero/infinity
cases. Across 44 good primes, 10 of 176 quotient tests remove whole
coefficient classes at every height. After incorporating all nine
existing affine restrictions and the full cyclic groups at prime 11,
the exact periodic surviving density is 319863371339/16137753327360000000
(roughly one in 50.45 million). Dependencies between primes were counted;
this is not a probability of solvability. All nine native cosets survive.

Of 35,000 sampled coefficient triples, 34,878 exceeded at least two
of the previous height bounds, 41 passed all recorded filters, and all
41 failed an independent fresh-prime test. An exact three-positive-pair
control illustrates why passing a finite sieve is not enough. A separate
test on 96 directions per axis excluded 4,737,927,168 pairs of odd
multiples through 1023 strictly outside both earlier bounds, with the
third group still unrestricted. No full rational original row was found.

Next work: use a larger-exponent coupled lattice or a different
parametrization to construct a genuinely rational original row; exploit
the new periodic congruence table to arrange compatible pairs before
enumeration. The original nine-cube witness gate and unchanged official
Lean checker remain required. Never submit a sieve or near-square as
the original proof.

The Lean 4.33.1 kernel checked the projective table at prime 11: exactly 166 of the 1,728 label triples pass. This finite count has no axiom dependencies. The group bases and global density are independently checked ordinary mathematics; the Lean file does not assert a rational row.

The seven-shared-entry layout theorem and its integer certificate are
included. Its eleven-cube construction was actually tried on all pivot
normalizations of two archives: 53,964 vertices, 28,504 edges, no
triangle in this graph. This is finite and leaves other inputs open.


## Checkpoint 14: all-height filters and a resumable research handoff

Root status: UNSOLVED. No exact nine-root witness, root Lean-checker
acceptance, upstream submission or landing. The latest verified
mathematical parent is a7fbf75eec5e13c6587a0045a778bb456d8d1d03.

- For all 58 oriented axes on nine full bases, coefficient cosets modulo
  5, 7 and 12 have been filtered at good primes. The periodic filters
  apply at unbounded heights. The fraction of classes modulo 420 that
  survive ranges from 68839/86436000 to 400649/6223392. Surviving
  classes remain; there is no all-height exclusion of a strip.
- The 119 reconstructed near-square layouts lose no different layout
  under multiset deduplication. Indeed any eight distinct nonzero rational
  cubes determine at most one semi-magic layout up to symmetries when a
  ninth value is unspecified. The separate finite linear-algebra proof
  uses the absence of three-term progressions of distinct nonzero cubes.
- On every one of the 238 oriented genus-ten curves, all three standard
  genus-two quotient Jacobians have rank at least two; the full Jacobian
  has rank at least ten. Finite Jacobian orders and the two divisor
  classes have independent arithmetic receipts. Thus classical Chabauty
  via the strict rank inequality on these specific curves does not apply.
- Foreground computation is RESUMABLE; no durable process is asserted
  to be running between automation invocations. Keep this one claim,
  and use latest worker state and expected-head CAS on resumption.
  The scheduled continuation already exists; do not create another.
- Next concrete direction: use all three audited full ordinary groups
  on the locally soluble rank-26 row surface. At good primes, compute
  the projective ratios of the full reductions (including ratio −1 at
  the elliptic origin); keep homogeneous zero/infinity cases. Sieve
  coupled coefficient cosets by the triple-ratio relation and attempt
  rational reconstruction on compatible lifts. This goes beyond the
  already-completed scalar cube residue and native norm boxes. On the
  119 eight-cube configurations, use the new unbounded congruence masks
  for higher descent, or genuinely new simultaneous moves. Do not
  repeat the three bounded triad joins or the listed genus-two tests.

## Checkpoint 13: 119 exact eight-cube seeds, full elliptic bases, and an all-places test

The original nine-distinct-positive-cubes problem remains **unsolved**.
No faithful root solution or disproof, root checker pass, upstream PR or
landing is asserted. This is a research checkpoint, not a submission.

- CubeRowContent.lean shows that a common divisor of the three pair sums
  in an original row divides twice the cube of the row gcd. In primitive
  coordinates it must divide 2. CubeEightNear.lean checks an explicit
  positive globally distinct six-line square with eight cubic entries
  and proves the forced ninth value 10040941 is not a cube. Both passed
  Lean 4.33.1 with only propext and Quot.sound. The existing three
  auxiliary modules and their receipts are retained.
- The small-height sum atlas covers 4,863,601 primitive pairs and 5,146
  nontrivial classes. From 28,953,886 original-row orientations it found
  119 primitive unordered eight-root sets (327 presentations), each
  with one positive distinct noncube. All 119 exact line totals were
  independently verified. Boyer's historical near-square is recovered. No
  novelty claim for the examples. Replacing whole columns in both axes
  on the 119 representatives covered 18,922,666 bounded combinations.
- Of the 238 generated three-point subgroups, 124 have rank three and
  114 rank two, certified by reduction minors and exact relations. A
  second atlas covers both signs of 17,099,411 primitive pairs and
  improves the available rank on 74 axes. Their enlarged tests covered
  8,331,946 choices. Nine separate full Mordell-Weil bases are certified
  through saturation (seven rank four, two rank five). Their 58 axes
  were tested on 100,663,398 bounded vectors. None gives a full witness.
- From seventeen original-row pair-sum classes, exact local conditions
  rule out 834 of 969 unordered triples at all rational heights. Only one
  survives at total rank above 24: ranks 7,9,10. Its original-row
  surface has points over R and **every** Q_p: 97 exact local certificates
  and a uniform smooth genus-ten bound cover all primes. This does not
  imply a rational row. The independently audited 7/9/10 bases give three joins leaving each possible third group unrestricted; 71,727,973,140 bounded presentations were excluded.
- Retained producer packets include the all-genus-four rank restriction,
  the quartic/pure-sextic generic same-class product exclusion, exact
  dependent-gap height cutoffs, cyclic index congruences, direct
  transverse joins and isogeny searches. Their scope and audit status
  are described per packet. The finite searches and generic restrictions
  leave other heights, classes or exceptional parameters open.

A separate two-column search in the original coordinates covered 13,116,656 eligible choices on 476 marked rows in the new atlas and returned no full witness.

## Checkpoint 12: rank-23 original-row construction and a third checked positive strip

The exact nine-entry cube-square theorem remains unsolved. No root checker
acceptance, submission branch, upstream PR, or landing is asserted.

- In Lean 4.33.1, CubeSexticStrip.lean proves that the positive integers
  (12597,6122883), (5556265,7374679), (734973,6126411) are all distinct
  and have the same horizontal difference of cubes. Kernel exit zero,
  empty stderr and no axioms; the earlier two checked reductions remain
  available. The optional cold rebuild of the original MagicSquares
  module for a direct-import wrapper timed out; that wrapper is not
  counted as checked. Neither calculation checks the original existence theorem.
- Two of the 24 new original rows have complete column group ranks
  11,1,11. PARI 3-descent bounds and eclib saturation give the central
  generator; the two outside groups use the full rank-eleven basis.
  A 24-row bounded experiment tested 4,275,640,512 comparisons, with
  matching independent native counts. A second test of the rank-23 cases
  covered 309,188,880 choices with |m| through 4096 and no independent
  bound on the last group. No local survivor in these domains.
- Ordinary finiteness: fixing the three pair-sum cube classes of a
  distinct positive original row allows finitely many projective rows,
  hence finitely many completions. Generic taxicab-surface Laurent
  monomials of arbitrary degree cannot supply six distinct positive
  projectively varying strip entries by polynomial identity. These
  arguments have been independently reviewed, not formalized in Lean.
- The cyclic-axis audit rules out two equal-class parallel additive gaps
  whose six normalized points belong to the same cyclic subgroup,
  including a rank-one common group. Its finite index residual, local
  height argument and independent arithmetic review are included.
- The ordinary rank-eleven directed-difference search and the 729 new
  degree-nine covering curves are recorded with reproducible finite
  experiments. At signed chart height 13 the new descent search of
  531,441 reduced charts left no candidate; controls and native replay
  are included. This does not exhaust the rational points on those curves.
- Producer packets for the genus-four symmetry and finiteness restrictions,
  the unbased degree bound, and the pure-sextic families are preserved
  with source and checks. They are ordinary research, not an audited
  exhaustive classification of all genus-four sources or a root proof.

## Checkpoint 11: checked Lean reduction and a fixed-row construction

The root problem remains **unsolved**. No nine distinct positive cube roots
passing the exact witness gate, full impossibility proof, original checker
receipt for the root, or upstream submission for it exists.

- **Kernel-checked Lean:** CubeGridReduction.lean proves the reversible
  coordinate change, preservation of positivity and global distinctness,
  and the two remaining equations for a third column. It checks the
  six distinct positive entries of the second Picard and new rank-eleven
  strips; both concrete proofs have an empty axiom list. CubeGridFinThree.lean
  proves equivalence using exactly the Fin 3, Injective2 and finite-sum
  proposition extracted verbatim from the pinned upstream source.
  Lean 4.33.1 exit zero, no warnings on either of these sources, no new
  axioms; the general equivalence uses only the standard three. Sources,
  stdout, source hashes, pins and axiom audits in root/lean-*.
- **Every fixed original row of three distinct positive rational cubes
  has finitely many rational affine completions, even allowing signed and
  repeated remaining entries.** The proof on the product of three column
  elliptic curves excludes every nonconstant rational elliptic translate
  using a pole of maximal multiplication index and Fermat exponent three.
  It is independently reviewed ordinary mathematics, not a Lean theorem.
  It is not effective and the choice of first row is unbounded.
  See root/line_sum/fixed-row-finiteness.md and root/fixed-row-review.md.
- **A new original-coordinate search:** for 25 possible totals we audited
  4601 primitive positive rows at projective height at most 2500; 14603574
  two-column multiple proposals have no local survivor. The row
  (71/288,59/96,131/144) has total one and complete rational column
  groups of ranks 4,4,2, with independent mod-five rank certificates and
  eclib saturation bounds 20,24,3. Three bounded-pair tests leave the
  other column unrestricted and cover 406263052 vector pairs across the
  three experiments. All six surviving orientations were reconstructed
  exactly and repeat entries with negative roots. See root/line_sum/.
- **Full rank-eleven ordinary basis and new positive rows:** exact inverse
  isogeny gives the full Fermat basis. An independent direct four-prime
  audit of all 19028 positive rows finds all 81 cosets, with 18794 outside
  the old image. The two-coordinate quotients and transverse constructions
  did not produce a new ninth cube in their stated ranges. One new
  rectangle has a fully saturated rank-eleven by rank-two product search.
  See w14_constructive/rank11/fermat-full.md, rank-thirteen.md, and
  root/ordinary_cosets_audit.json.
- **Rank-two quartic sources:** the new independent complementary-curve
  and dessin audit reproduces the full classification for separable
  rational quartics, without assuming a bielliptic starting form.
  Its independent permutation counts are 0,120,5040 labelled connected
  covers in degrees 4,5,7; explicit algebra distinguishes the two
  remaining marks. This concerns function-field directions and does not
  decide isolated numerical specializations. See w14_quartic_audit/.
- **Two prescribed parallel cube-gap classes admit only finitely many
  positive projective strips**, including equal classes; the remaining
  gap and the perpendicular classes vary freely. The independent review
  treats torsion and the exceptional class 2 explicitly. See
  w14_constructive/two-gap-finiteness.md and w14_two_gap_review/audit.md.

The separately frozen second-Picard opposite-pair calculations, new
genus-four low-degree source bounds, and perpendicular-class corollary
are research packages with their stated scope, not general nine-cube
exclusions. The proposed effective cyclic equal-gap exclusion should be
used only with its detailed proof, primitive-divisor reference and exact
finite calculations. Do not repeat already covered finite boxes, and
do not submit this auxiliary material as a root solution.

## Checkpoint 10: full rank-eleven basis, new positive strips, and an all-height denominator bound

The full target `MagicSquares.exists_semi_magic_square_cubes` remains
**UNSOLVED**. There is no nine-entry witness, full impossibility proof,
official Lean receipt, root submission, or upstream landing for it. This
checkpoint belongs only to w14 on issue57.

1. **All eleven Elkies–Rogers generators give the full weighted rational
   group, together with its order-three torsion.** A positive lower bound
   on every nonzero canonical norm and an exact regulator enclosure give
   an unconditional index bound. Independent interval arithmetic improves
   the index bound to 1707. Two implementations check all relevant primes,
   including 3421 finite-field character rows for the 311 non-three primes
   through 2080 and a full rank-twelve check at three. The complete descent
   kernel has 81 cosets of the old tripled free lattice. These are new
   search directions, not a claim of exhaustive search over rank eleven.
   Source: `w14_constructive/rank11/saturation.md`; independent review:
   `w14_cubic_trace/after10/rank11_audit/` and
   `root/rank11-saturation-review.md`.
2. **Two explicit quartic Picard twists yield verified positive six-root
   strips.** The complete bielliptic quartic rank-two classification has
   rational twist representatives s=1 and s=-3. Both full bases and the
   positive specializations t=15 and t=27 are exact. For the first twist,
   its specified opposite pair has no generic positive completion on any
   canonical fixed-gap cover; this does not exclude isolated numerical
   grids. See `root/picard-classification-review.md`,
   `root/second-picard-review.md`, and `root/picard-pair-review.md`.
3. **A new positive rational column on the specific t=15 strip must have
   a common reduced denominator B with**
   log2(B) > 8689008553833264266683747004077076.
   This uses the full opposite rank-two group, 405108 local reduction
   admissions at 106 primes, and all lifts through thirteen exact modulus
   stages. A new vector must escape the three known residue centers
   modulo 59554861325079120. The quantitative height argument is exact,
   with an explicit rational eigenvalue lower bound 60207/8192. The root
   replay regenerated the native PARI tables byte for byte, reran every
   residue stage, and checked the height. It is a necessary condition for
   one strip, not a contradiction. See `w14_t15/positive_strip.md` and
   `root/t15_review_receipts.json`.
4. **Each fixed triple of rational cube classes admits only finitely many
   positive distinct projective columns.** The Mordell–Lang argument
   applies to the closure of the positive rational locus; it does not
   require that locus to be dense in the whole incidence surface. It gives
   no complete effective point list, and the cube classes can vary. The
   accompanying fixed-triple triangle search checked 6975590400 pairs in
   its two specified coefficient boxes with the third point unrestricted.
   See `w14_constructive/fixed-classes-finite.md` and the independent
   audits in `w14_fiber0/classes_audit/` and `triangle_audit/`.
5. **For the two prescribed offsets on shared fiber 3 the common shift
   cube class is forced at all pivot heights.** Two other rational classes
   survive local tests but are excluded using their full rank-one groups.
   On the surviving class the stated 214358881-vector source box gives
   only the old pivot. See `w14_constructive/shift-class-rigidity.md`
   and `w14_fiber0/shift_audit/review.md`.
6. **A branch-orbit bound applies to direct Fermat section ranks in any
   degree.** The integral lattice argument controls rational rank using
   the fixed vectors of the branch divisor module. For a separable quartic
   gap, rank two forces two quadratic factors over Q, at least one split
   over Q(omega). Separately, a primitive cyclic mixed-trace source with
   some type-two branch satisfies 2r1+r2>=18 under the stated hypotheses.
   See `root/branch-orbit-review.md` and `root/primitive-cyclic-review.md`.

The proposed extension from bielliptic quartics to *all* quartic gaps,
including the two-prime CM gluing bound and the degree-five/seven dessin
enumeration, is preserved under `QUARTIC_CLASSIFICATION_SHA256SUMS`.
Its full independent reconstruction is in progress at this checkpoint.
The three numerical Picard packages are archived as producer calculations,
not additional independently reviewed global exclusions. The corrected
parameter search has **88**, not 87, degenerate or nonpositive cube hits.

New construction now uses the full ordinary inverse basis on the rank-eleven
curve and opposite curves generated from its positive rows. A separate
direction investigates genuine genus-four (3,3) gap families. Any proposed
nine-root candidate must pass `root/verify_cube_witness.py`, then the exact
pinned official Lean checker before submission.

## Checkpoint 9: full weighted groups and broader family constraints

The canonical worker remains **w14**, branch `research/math-fleet/w14`, run
`w14-cube-20261204t0602z`, issue57. No other lane or problem was taken.
The full nine-cube target is **UNSOLVED**. These are ordinary auxiliary
results and exact bounded calculations, not an official root Lean proof.

1. **Both shared weighted fibers now have independently checked full rank-four
   groups.** For the strip (81,145,300)/(456,460,495), a fourth generator comes
   from a dual quartic; exact independence and exhaustive saturation through
   179 prove the full free basis. A separate agent checked all 41 prime indices
   with 165 finite-field character rows and reproduced the 124,454,421-vector
   cube sieve independently. Only the pivot and two old columns survive.
   See `w14_constructive/weighted-fourth.md` and
   `w14_cubic_trace/after10/weighted_review.md`.
2. **The other shared weighted fiber's missing generator was recovered on a
   degree-nine covering.** For the strip
   (3735,6399,11455)/(35970,36024,36340), the exact Eisenstein triple lifts to
   an independent fourth point. The independently repeated saturation bound
   is 258, index one. Its complete descent coset has no new column within
   the stated 227,057,191 coefficient vectors. See `w14_fiber0/fiber0.md`,
   exact coordinates, covering certificate, and `audit_shared_zero*`.
3. **Variable pivots were tested across both complete descent-coset types.**
   The first fiber used 131,609,088 ordered pivot-partner checks; the second
   used 394,692,608. No pivot had three matching partners. Exact two-partner
   matches reproduce only the known strips. These are finite coefficient
   ranges on these two fibers. Separately, the common-radical curve for
   three distinct nontorsion fixed offsets has genus 55 (37 in the specified
   opposite-flex exception). See `w14_constructive/variable-pivots.md`.
4. **The visible-plane quartic construction for moving (1,4,16) is excluded.**
   The complete finite plane classification has 122 supports, with six fully
   supported residual quartics. Independent exact discriminant identities
   and squarefree reductions give at least 6120 odd branch places and genus
   at least 3057 for each geometrically irreducible quartic. This concerns
   precisely the plane sections described in the proof, not all quartic
   reparametrizations. See `w14_cubic_trace/next/quartic_residual_planes.md`
   and `root/quartic-plane-review.md` with two independent audit scripts.
5. **Both axes of the prescribed mixed traces two and three require at least
   five geometric branch places in a nonconstant rational family.** All
   constant-gap genus-zero/one families, including fixed displacement and
   the opposite axis, are excluded. A sharper differential and real-image
   argument gives 2r1+r2 >= 9. At five branches only (4,1) survives; at six,
   (0,6) does not. These statements do not constrain isolated numerical
   grids. See `w14_free_rows/fixed_displacement.md`, `opposite_axis.md`,
   `w14_cubic_trace/after9/saturated_ramification.md`, and the independent
   reviews in `after9/addendum_review.md` and `root/small-branch-review.md`.
6. **Equal cube-class rectangles have a local index constraint at every
   prime at least five.** The doubled-index case reduces to cube class 7
   with a rank-one elliptic quotient of a remaining genus-two equation;
   that residual case is not declared closed. See
   `w14_constructive/equal-class-indices.md` and the independent
   `w14_fiber0/equal_class_review.md`.

Current new work attacks rational shifts in a newly constructed rank-two
Picard family and independent weighted constructions. These later working
files are not included as verified results in this checkpoint.

**Publication distinction.** The previous whole MO485909 proof remains on
its separate signed publication lane; at 06:42 UTC its receipts were queued
and no canonical proof file was present. No duplicate filing was made.

**External action distinction.** An attempted detailed checkpoint8 public
desk note was rejected by automatic approval review. It was not posted;
the proposed text is preserved only as such. See the blocked receipt.
The existing desk lease heartbeat succeeds, and the GitHub claim persists.

## Checkpoint 8: independently reviewed complete family results

The active worker is **w14**, branch `research/math-fleet/w14`, run
`w14-cube-20261204t0602z`. The former cube-square branch is an archive/alias.
The authoritative claim is `research/math-fleet/workers/w14/STATE.json`.
The existing exact problem and issue57 were preserved during the atomic
numbered-branch migration; no other worker's lane was taken.

The following are complete ordinary auxiliary results with exact evidence.
They are not a full root solution, a Lean checker receipt, or an upstream merge.

1. **All cubic rational parameter changes of the moving (1,4,16) strip are
   excluded.** The complete trace bounds leave 736 tuples; a line argument
   removes 693, and 43 exact fibers close the rest. Root's independent
   polynomial-field census and differential series reproduce all 63 simple,
   six double and six triple contacts. See `w14_cubic_trace/all_cubic_1416.md`,
   `root/cubic-family-review.md`, and the two independent JSON receipts.
2. **No rational parameter change of any degree can supply a new column in
   that strip if even one cube value descends to the original base.** A
   rational radical has only two rational branch points; a small residue
   obstruction at 19 excludes every possible pair. See
   `highrank_after7/descending-cube-values.md` and `root/descending-cube-review.md`.
3. **Both signed-index-eight/nine strips have no rational-cover completion
   retaining two roots from the old base**, at any cover degree or height.
   Full generic groups and uniform ramification bounds leave 2716 signed
   indices. All 8148 residual derivatives were independently reproduced.
   See `global_after6/six_rational_radicals.md`.
4. **All three canonical elliptic seed families are closed for every rational
   constant gap.** For (-8,1,2), (9,1,-3), and (1,4,16), good-reduction inertia,
   160 independently checked Cartier certificates, and torsion-free local
   descent give complete selected pair groups over the elliptic parameter.
   The remaining cube-root condition is excluded at all eligible indices.
   See `w14_constructive/elliptic-seed.md` and
   `w14_free_rows/elliptic_seed_review.md`. Isolated fibers and further covers
   remain outside the theorem.
5. **Positive real trace uniqueness and a general rational content theorem**
   constrain mixed traces two and three. The latter treats every prime,
   including three. A separate exact search excludes its stated primitive
   seed pivot through 16000 with the other new roots unbounded. See
   `w14_free_rows/real_trace.md`, `denominators.md`, and
   `root/positive-trace-and-content-review.md`.
6. **Every nonconstant-difference arithmetic progression of multiplier maps
   on a fixed rational Fermat elliptic parameter curve, including rational
   translations, is excluded for the prescribed opposite trace three.**
   Real torsion collisions, monic specialization and complete Sturm/Galois
   certificates cover all integer indices. A second agent independently
   reconstructed discriminants and finite-field certificates. See
   `w14_free_rows/multiplier_sections.md`, `translated_sections.md`, and
   `w14_cubic_trace/audit_free/review.md`. The fixed-displacement case is not
   included in this checkpoint's claimed theorem.

**Residue-proof clarification.** A simple residual zero need not individually
Hensel-lift through numerator/denominator cancellation. The corrected proofs
use specialization of divisors, or the exact Kummer identity before Gauss
reduction. The finite certificates are unchanged. Read
`root/residue-branch-review.md` when using earlier radical receipts.

Work continues on independent numerical directions, broader geometric
families, and complete mixed-trace constraints. No full nine-positive-distinct
cube candidate has passed the exact root verifier. Later working files are
not part of this immutable manifest unless explicitly listed.

## Checkpoint 7: complete parameter-change results

The moving (1,4,16) six-root family now has two further complete exclusions, with independent review and exact arithmetic:

1. **Every quadratic rational reparametrization is excluded**, without a branch-height or scalar-twist bound. Full saturated pair groups, a Riemann–Hurwitz degree bound and simultaneous trace conditions reduce the problem to twelve explicit intersections. Exact old-section multiplicities and a good-reduction residual-divisor argument close all twelve. Read `algebra_after6/all_quadratic_1416.md` and `root/quadratic-family-review.md`. The root's separate scalar-arithmetic program reproduces every degree-two intersection and tangent calculation.
2. **Any rational base change retaining two of the three new roots is excluded**, with no restriction on its degree or height. A genus-zero cubic radical would have at most two branch places. The full pair groups and a uniform ramification bound leave exactly 388 mixed signed indices; 1164 independently reproduced Hensel derivatives give three simple branch points for every one. Read `highrank_after6/rational-cube-radical.md` and `root/cubic-radical-review.md`.
3. **All six pair groups for the moving signed-index families (-8,1,2) and (9,1,-3) are completely known over Q(u).** Each has free rank two with the two visible columns as a saturated basis. Read `global_after6/six_generic_groups.md` and `root/six-groups-review.md`. A numerical specialization can gain independent points.
4. The exact full-product searches on the two stated rank-one-by-rank-two four-root rectangles exhaust 1,537,264,016 signed triples each in the stated boxes, with no marked-height condition. The separate 72 paired-half resultant equations exclude their specified parent choices at all nondegenerate rational parameters. Their finite coefficient/parent scopes remain explicit in `global_after6/full_product.md` and `half_sections.md`.

The earlier bounded quadratic branch census through height 80 is independently reproduced in `algebra_after6/anti_branch_audit.*`; the uniform quadratic theorem is stronger and does not rely on treating that bound as exhaustive.

**Current constructive work** uses numerical rank-eight four-root cores, unequal traces with freely chosen old rows, and higher-degree parameter changes in which the relevant roots genuinely move. These are active research, not completed root proofs. The exact candidate gate still has no full positive nine-distinct-root witness.

The refreshed operations guide permits this existing foreground run to continue from its prior claim. A read-only attempt to register it in the new operations queue returned `finish_existing_work`, with no mutation; neither registry had a competing exact cube target. The unchanged planner and exact snapshots are bound in `root/operations-reconciliation.json`. Successors must reconcile the new registry and this prior claim before mutable work.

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

Choose a normalized axis root r of maximal rational height among the four axis roots. On `X^3+Y^3=r^3-1`, the pivot `(r,-1)` and both opposite-axis neighbors cannot lie in a cyclic subgroup whose pivot index is less than eight. Consequently its elliptic curve has rank at least two, or its full rank-one pivot is at least eight times a generator, up to sign.

The height inequality `n^2<=2k^2+4`, exact real order arguments, local gcd bounds and independently derived polynomial estimates prove the exclusions for indices one through seven. The forced generator-height bounds at indices five, six and seven are respectively two, one and three; the resulting complete signed censuses have no eligible pivot with two neighbors. A half-index neighbor is impossible at any ambient rank, with the elementary rectangle certificate `z(s-r)=s`, which forces `H(s)>H(r)`. See `global2/first_possible_index.md`, `global2/half_index.md`, and `algebra2/first_indices_prime_audit.md`.

**The local index-eight threshold is sharp.** Exact rank-one curves with parameters 1519 and 316 supply six distinct positive roots with full pivot indices eight and nine, respectively, and the pivot really has the greatest axis height. The larger earlier index-sixteen control has the same property. Independently reviewed prime-twist arguments give infinitely many examples at fixed full index eight and at fixed full index nine. These are six-root configurations, not complete grids. A future proof cannot exclude every higher-index rank-one direction using only this local two-neighbor information.

For each of the three explicit controls, both opposite curves have saturated rank-two known subgroups. Exact height forms and independent finite-group certificates show that an extension retaining the chosen pivot as a maximal-height axis would require rank at least three on both opposite curves. Higher-height extensions are not excluded. See `global2/missing_corner.md`, `global2/low_index_families.md`, and the separate audits in `algebra2`.

### A positive seed with a fully certified rank-six weighted group

The three pairs `(2,15), (9,16), (33,34)` share cube difference 3367. Their weighted curve has cube-free parameter `d=4222483867=7*19*31*61*103*163`, with minimal model

    y^2+y = x^3 + 4457342501768818422.

It has **unconditional rank six**, rational torsion of order three, and a completely certified free basis. In addition to fresh PARI and eclib records, an independent 7-by-6 cubic-character matrix gives rank upper bound six by algebraic 3-isogeny descent; six independent points attain it. Independent modular certificates cover every prime up to the saturation bound 2077. No analytic-rank conjecture, BSD or GRH is needed for this rank assertion.

All eligible descent classes are represented by a full kernel of index nine in the free lattice; the torsion coefficient is fixed. The exact search of its entire coefficient box `[-28,28]^6` tested **34,296,447,249** vectors at 46 primes and retained only the pivot and two original columns. A separate moving-pivot search across all five descent symmetry types, with reduced coefficients in `[-2,2]^6`, tested **1,220,593,752** ordered differences. Its 97 potential pair collisions gave 96 noncubes and the original positive six-root pair; there was no compatible triple. These remain finite exclusions.

Read `highrank/seed-3367.md`, the exact source/input/output files, and `algebra2/rank_six_audit.md`. The new higher-rank search is a direct attack on the full ninth-cube condition. Neither its rank certificate nor its finite searches are a root solution.

### The singular auxiliary equation is completely solved

The only rational pair satisfying `(t^3+2)(10-q^3)=27` is `(1,1)`. With `r=tq`, its quadratic discriminant gives `Y^2=r^6+94r^3+49`. The official public Magma 2.30-1 calculator proved the full Jacobian group `Z/3 × Z/3 × Z`; both proof flags were true. Chabauty and a separate complete point routine agree on exactly the finite points `(0,±7),(1,±12)` and two points at infinity. Simple valuations exclude all lifts except t=q=1.

This closes the entire singular `z=-1/3` fiber of one reflected-chord construction. The exact inputs, unedited responses, hashes, derivation and independent audit are in `root/singular-*` and `structure/independent-singular-review.md`. **This is external computer-assisted mathematics, not Lean kernel verification.**

### Rational families must leave several simple classes

For a nonconstant rational weight v(s), put `D=v(1-v)` and `E'_D:Y^2=X^3+16D^2`. The pivot and any two distinct compatible column points must generate free rank at least two over Q(s), including after a parameter change adds division points. The proof uses primitive Eisenstein torsion and four hand-checked exceptional pairs. Independent derivations agree; no finite computation is required. Originally admissible universal multiples need a cubic cover of genus at least seven. Isolated rational weights remain possible. See `elliptic/rank-one-family-obstruction.md` and `algebra/rank_one_rational_families.md`.

For degree-two weights, a Galois-module bound excludes the generic case where all three fibers above 0,1,infinity remain irreducible over Q(sqrt(-3)). A special quadratic weight has an exact saturated rank-two basis. It admits no third independent section whose ordinate is still degree two, and every nonpivot column in any compatible pair has degree at least eight. These statements have a fresh independent audit, including isogenies divisible by three, every ramified/infinite valuation, and the affine automorphism argument. See `elliptic/quadratic-weight.md`, `elliptic/three-quadratic-sections.md`, `elliptic/quadratic-weight-degree-five.md`, and `review/quadratic-audit.md`.

A stronger classification now determines every quadratic weight with a second independent rational section of degree two. With six simple branch points, the two sections form a saturated free rank-two basis, whether the associated involutions commute or do not commute. No section of arbitrarily high degree adds a third independent direction. The proof covers the exceptional conic parameter -1, the regular-hexagon case and its rational twist. Numerical specializations may still have greater rank. See `highrank/commuting-conic.md`, `highrank/noncommuting-quadratics.md`, and their independent `algebra2` audits.

A separate theorem on abelian parameter varieties shows that a cube ratio `(b(S)-b(P))/(b(T)-b(P))` for three distinct nonconstant elliptic quotient functions forces their map differentials to be proportional. This excludes independent-direction constructions on the entire universal two-parameter conic cover, including finite étale isogeny covers. It leaves one-parameter subvarieties and isolated rational specializations. See `highrank/abelian-base.md` and `algebra2/abelian_base_audit.md`.

For a fixed positive taxicab rectangle whose two axis-gap cube classes differ, a nondegenerate varying completion cannot be parametrized by a curve of genus at most two. The proof excludes congruent full prime-torsion modules in the two elliptic isogeny classes and the required genus-two gluing. Equal gap classes and isolated rational completions remain open. See `algebra/unequal_gap_low_genus.md`.

### Complete height exclusions for the five-cube construction

The independent integer certificates in `root/fixed_ratio_selmer.py` and its transcript also confirm every numerical rank-one hypothesis for the eighteen ratios by algebraic 3-isogeny descent.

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
| Variable first column and 55 selected sections | 138,370,165 primitive triples; 7,610,359,075 section cases | No positive distinct second column |
| Specified reflected-chord specializations | 34,897,720 points up to sign on 21 saturated bases | Degenerate U=1 preimages only |

The H200 graph was separately exhausted without the modular filter: all 74,792,565 pairs agree. Full saturation removes missing subgroup classes; it does not make a bounded coefficient box exhaustive. The first weighted subgroup missed two admissible cosets; the complete-kernel rerun supersedes it. A separate local sieve initially missed finite covariant images of projective source points at infinity; it was corrected, fully rerun and independently reviewed.

The new moving two-gap elimination covers unbounded rational generator parameters but a specified finite set of point indices and a particular choice of common seed. Its exact coverage and current independent-review status are stated in `global/full_grid_obstructions.md`. It must not be treated as a full classification of all rational points.

## Methods that do not currently close the remaining cases

For each of 55 documented positive fixed-gap seeds, the genus-ten Jacobian has rank at least ten by independent reductions on seven quotient factors. For any positive distinct rectangle at fixed cross-ratio, all four elliptic factors of its genus-four curve have positive rank. Thus ordinary rank-less-than-genus Chabauty does not apply to those fibers. These results obstruct that particular method, not the existence of a rational point. Failed or timed-out external computations are not negative mathematical results.

## Reproduction and publication standard

This tree contains original programs, selected exact inputs, raw successful outputs, complete ordinary proofs and independent reviews. Executables, downloaded runtimes, full third-party papers, large reproducible intermediate tables and private desk tokens are excluded. Topic files give exact commands and input reconstruction.

Tools used include Python 3 with Fraction/SymPy/NumPy; C++17/20, GMP and OpenMP; PARI/GP 2.17.2; eclib 20250122; and the official public Magma 2.30-1 calculator. Reproduction should preserve all poles, bad-reduction sentinels, exceptional cosets, sign choices and projective endpoints documented in the sources.

A future witness must pass exact positivity, all nine distinctness conditions, denominator clearing, reindexing and all six line sums. Then the unchanged pinned official Lean checker must accept the full source-faithful target. Only that exact checked solution should enter a clean upstream submission, with duplicate/priority checks and actual landing verification. No ordinary auxiliary theorem or finite search is substituted for that final standard.

## Active construction directions after this checkpoint

Disjoint agents are working on direct opposite-curve completions of the moving index-eight and index-nine six-root families; weighted completions of the moving (1,4,16) family; and a structural search for compatible triples on the fully certified fixed rank-six weighted curve. These are active root attacks, not completed proofs. Continue from the newest branch state and avoid repeating the finite boxes above.

The exact witness checker `root/verify_cube_witness.py` accepts only rational input, verifies positivity and all-nine distinctness, checks the additive identities, reindexes, clears denominators and independently checks every integer row/column sum. It emits a proposed Lean source only after a complete witness passes. No full witness has passed it in this work, and no generated source is currently an official Lean receipt.


## Checkpoint 6 — complete generic group and new numerical directions

The full cube-square target remains **unsolved**. There is still no full positive
nine-cube witness, global impossibility proof, official Lean root acceptance,
root submission, prize, or canonical upstream landing.

### Complete results with independent review

- **The entire natural (1,4,16) family is closed.** Its weighted elliptic group
  over Q(u) has exactly rank three and a full saturated basis consisting of its
  pivot and two known columns, with torsion Z/3. On the associated genus-1348
  cover, an exact characteristic-19 Cartier calculation has the relevant
  nonzero eigenvalue with algebraic multiplicity exactly three. Independent
  implementations agree. Riemann–Hurwitz bounds every eligible section; 51
  individually checked noncube values exclude all noncontrol points among the
  54 residual vectors. No rational-function section completes the natural
  family. See [full group](highrank_next/generic-rank-1416.md),
  [all-index argument](highrank_next/all-index-1416.md), and
  [independent audit](algebra4/function_field_audit.md).
- **Rational reparametrization cannot add division points in this span.** An
  independent section gained on a cover, or an isolated numerical parameter,
  remains possible. See [division proof](highrank_next/basechange-saturation.md).
- **Moving index-eight/nine opposite lattices are closed at all parameter
  heights under the marked maximum-height condition.** Both integral point
  coefficients are unrestricted. Ten concrete third-gap curves additionally
  have their whole rank-two groups recovered and every height-eligible point
  checked. The root independently reproduced all ten rank upper bounds with
  separate 3-isogeny matrices. See [moving proof](global2/family_lattice_obstruction.md),
  [complete ten groups](global2/third_gap_full.md), and
  [independent rank review](root/third-gap-review.md). A larger new axis can
  escape the stated marked-height condition.
- **Structural point replication is restricted.** The marked genus-ten column
  curve has trivial rational automorphism group whenever it has a nonbranch
  rational point. Every rational family of full nondegenerate grids has
  projective image dimension at most two. See
  [automorphisms](algebra3/branch_symmetry.md),
  [review](root/marked-curve-symmetry-review.md), and
  [dimension proof](highrank_next/threefold-obstruction.md).

### Precisely scoped constructions and searches

The fixed rank-six seed was subjected to all marked residual planes, quadrics,
and cubics uniquely determined by contact at its three rational points and
four quadratic marking orbits: 23, 742, and 10,057 sections. All residual
rational projections were exactly lifted; none yields a new rational column.
These are all-height residual calculations for the specified sections, not a
rational-point classification. See [construction](algebra3/residual_construction.md).

The selected cubic-field elliptic quotient has certified rational rank zero,
but its trace-zero surface contains the original curve and the local closure
of the known subgroup. The rank comparison alone therefore does not give a
complete Chabauty calculation. Its exact coefficient search covers
1,200,120,003 triples, leaving only seven known/boundary controls. An attempted
external rank calculation was blocked by automatic approval review and
produced no mathematical result. See [trace-zero analysis](algebra4/cubic_tracezero.md).

Boyer's published eight-cube near-solution supplies another complete rank-four
ambient group. All 214,358,881 vectors in its full-basis box [-60,60]^4 leave
only the identity and two original rows. An independent unfiltered 625-vector
control and exact rational lifting agree. The infinite group is not exhausted.
See [Boyer core and receipts](root/eight-cube-boyer/README.md).

### Current constructive work

The next work uses complete rank-one-by-rank-two groups on two four-root cores,
allowing both added directions to vary without the marked height restriction;
and examines rational base changes of the (1,4,16) family for genuinely new
independent sections. Work after this snapshot is in global_after6 and
highrank_after6, with review kept separate. Read live STATE.json before
assuming a task is available. No previously closed family or finite box should
be silently rerun as new progress.
