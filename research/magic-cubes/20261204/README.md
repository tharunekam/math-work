# Nine distinct positive cubes: active full-problem research

Exact target: `MagicSquares.exists_semi_magic_square_cubes`.

Find nine globally distinct positive integer cubes in a 3×3 array with equal row and column sums, or prove impossibility. Diagonals do not enter the condition. **The full problem remains unsolved in this checkpoint.** No nine-cube witness, root-level impossibility proof, Lean acceptance, prize award, or upstream solution is claimed.

## Ownership and exact deliverable

- Owner: `tharunekam`, ChatGPT research lead.
- Public claim: https://github.com/tharunekam/math-work/issues/57
- Problem: https://lefttosolve.com/p/MagicSquares.exists_semi_magic_square_cubes
- Public PLAN note: 1163361; auxiliary-case note: 1165810.
- Isolated branch: `research/math-fleet/cube-square-20261204`.
- This branch leaves the live w06/MSE69180 work and all other claims alone.
- The earlier complete MO485909 proof remains in its existing signed publication lane. Both receipts were still queued, with no rejection or upstream landing recorded, at the 2026-12-04 01:21 UTC refresh. No competing filing was made.

The historical €1,000 and champagne offer is Main Enigma 3 in https://plus.maths.org/os/latestnews/may-aug10/magic/index . Present payment terms have not been reconfirmed. Boyer's source statement is also at https://www.primepuzzles.net/puzzles/puzz_412.htm .

## Exact reduction

For an additive grid of rational cubes `r[i,j]^3 = A[i]+B[j]`, reindex with
`m[i,j] = r[i+j,i+2*j]^3`, taking indices modulo 3. This gives a semi-magic square. The inverse transformation carries every 3×3 semi-magic square to an additive grid. Common root-denominator clearing gives integer cubes without changing positivity, distinctness, or equal sums. Sorting the two offset sets and dividing all roots by the positive minimum normalizes the corner root to 1.

A second exact formulation uses `S_D = {l > 0 rational : l^3+D is a rational cube}` for positive cube-free integers D. The root problem asks for a triple in S_D that a common positive rational scale carries into S_E, with the two nonzero shifts different and all nine resulting roots distinct. The scale need not be one and D may equal E. See `structure/homothetic-results.md` for the equivalence and exact witness checks.

## Completed auxiliary mathematics

### One rational equation is fully classified

The only rational pair satisfying

    (t^3+2)(10-q^3)=27

is `(t,q)=(1,1)`. The reduction puts `r=tq` and `Y=20t^3-(r^3+7)` on

    Y^2=r^6+94r^3+49.

Official Magma 2.30-1 returned a proven full Jacobian group `Z/3 × Z/3 × Z`, with both proof flags true. Chabauty and the separate complete genus-two point routine agree on exactly `(r,Y)=(0,±7),(1,±12)` and two points at infinity. At r=0 the original equation would force a rational cube to have 2-adic valuation −1; at r=1 it gives `t^3=1` or `−1/5`, of which the latter has 5-adic valuation −1. This yields exactly t=q=1.

Consequently the entire singular `z=-1/3` fiber of the two-reflected-chord construction has no nondegenerate positive solution. This is an external computer-assisted auxiliary theorem, **not Lean kernel verification** and not an exclusion of other fibers. The exact programs, unedited responses, SHA-256 record, derivation, and independent review are in `root/singular-*` and `structure/independent-singular-review.md`.

### Rank one cannot parametrize compatible columns

For any nonconstant rational weight v(s), put `D=v(1-v)` and consider

    E'_D: Y^2=X^3+16D^2,
    P0=(-4D,4D(2v-1)), b(P)=(Y(P)+4D)/(8D).

Two nondegenerate compatible columns require `b(P)/v`, `(1-b(P))/(1-v)` and their difference ratio to be cubes. The pivot and any two such columns must generate a group of free rank at least two over Q(s). The proof includes rational changes of parameter that add division points. It uses primitive Eisenstein torsion in the constant cubic cover to exhibit at least three branch points, which prohibit a rational parametrization; four small exceptional pairs are handled directly. This proof has independent derivations and review and does not depend on a finite search.

For the narrower set of originally admissible universal multiples, the required cubic cover has genus at least seven. **Isolated rational weights and rational families of rank at least two remain open.** See `elliptic/rank-one-family-obstruction.md`, `algebra/rank_one_rational_families.md`, and the independent universal-section audits. The exact small-index checks are corroboration, not proof prerequisites. None of these statements has been formalized in Lean here.

## Completed finite searches and exact scope

| Construction | Tested finite domain | Outcome |
|---|---|---|
| Normalized rational-axis graph | 2,736,187 axis fractions of height ≤3000; interior roots unrestricted | 5,231 exact edges, no four-cycle; every edge independently checked |
| Homothetic positive-root libraries | 615,660 roots on 80,225 twists; 306,405,059 pair records representing all 1,524,925,992,219 within-library triples | 1,206 exact two-root matches, no three-root match |
| Direct extensions of those 1,206 positive six-root grids | 146,152,728 two-generator coefficient cases | Exact survivors were poles, identities, or input columns |
| Weighted gap-999 seed, full admissible kernel | All 1,632,240,801 vectors in [-100,100]^4, tested at 42 good primes | Only pivot and two input columns |
| Same seed, complementary full rank-four projection | 76,235,043 vectors, including all three torsion shifts | Only infinity and two input columns |
| 352 additional positive seeds | 41,412,448 coefficient vectors across three specified directions, 25 primes each | Precisely three controls per seed |
| Specialized reflected-chord target curves | 34,897,720 nonzero points up to sign on 21 fully saturated rank-three/rank-four bases | All surviving rational preimages were the degenerate U=1 case |

The H200 axis graph was independently exhausted without the modular filter: all 74,792,565 pairs agree. The height-3000 graph being a forest is only a finite observation. Every search table records its own precise lattice or root-library restriction. These finite computations are not a proof that a positive nine-cube grid does not exist.

Two concrete coverage defects were found and corrected:

1. The first weighted rank-four subgroup omitted two admissible cosets. Full eclib saturation, exact 3-descent, and a complete kernel basis now cover them in the stated finite box. The older bound is superseded by `weighted_full_sieve100*`.
2. The first specialized local sieve omitted projective source points reducing to infinity but having finite covariant image. Those images were added, the complete ranges rerun, and the corrected tables and survivors independently reviewed.

The full-kernel basis is `K1,K2,P0+G,P0-2G`. Its coefficients are still bounded; saturation does not make a finite coefficient search exhaustive in height. See `algebra/projective_four_point.md`, `elliptic/results.md`, `structure/higher-rank-review.md`, and the exact input/output files.

## Why one tempting completion method is unavailable

For each of 55 specified positive six-root seeds, the fixed-gap genus-ten Jacobian splits into four elliptic and three genus-two factors. Independent reduction certificates show rank at least two on all 165 genus-two factors; the four elliptic factors each have positive rank. Thus the full Jacobian rank is at least ten. Classical Chabauty's rank-less-than-genus hypothesis is unavailable on these specific fibers. This does not classify their rational points or exclude other methods. The sources and certificates are in `elliptic/genus2_*`, `elliptic/ellquotrank.*`, and `elliptic/results.md`.

## Reproduction and evidence

The tree contains original programs, selected exact inputs, successful output records, ordinary mathematical proofs, independent audits, and the official Magma responses. It excludes executables, downloaded runtimes, full third-party papers, and private desk leases. Large deterministic intermediate tables can be regenerated from the commands in the topic documents.

Requirements vary: Python 3 with Fraction, SymPy and NumPy; C++17/20, OpenMP and GMP; PARI/GP 2.17.2; and eclib 20250122 for the saturation certificates. The successful external genus-two computations used the official public Magma 2.30-1 calculator. A later slow genus-two request that returned a transport failure supplied no mathematical result and is not used as evidence.

For the graph:

    g++ -O3 -std=c++20 -fopenmp root/rational_graph.cpp -o /tmp/rational_graph
    /tmp/rational_graph 3000 root/edges-3000.tsv 4
    python3 root/verify_graph.py root/edges-3000.tsv --height 3000

For the complete weighted kernel, work in `algebra/`:

    python weighted_descent.py
    g++ -std=c++17 -O3 weighted_seed_sieve.cpp -lgmpxx -lgmp -o /tmp/weighted_seed_sieve
    /tmp/weighted_seed_sieve 100 42 100 weighted_kernel_model.txt > /tmp/weighted_full_sieve100.txt
    python weighted_seed_verify.py /tmp/weighted_full_sieve100.txt weighted_kernel_model.txt

A future candidate must pass exact positivity, all nine distinctness conditions, and all six sum checks before an unchanged pinned Lean checker and one clean submission can be considered. No pending submission for this root exists in this checkpoint.
