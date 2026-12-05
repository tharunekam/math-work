# A087597 research on triangular numbers and adjacent digit differences

The registered root asks whether infinitely many triangular numbers have triangular adjacent-digit differences. Let T(n)=n(n+1)/2. Read the decimal digits of T(n) from left to right and concatenate their adjacent absolute differences to obtain D(T(n)). The root and the registered existential block construction remain open.

## Exact sequence evidence

* [Complete 150-billion census](census/FULL_150_BILLION.md) proves that the 22-digit member 2,240,209,770,490,429,892,560 is unique at that length. It gives both A087599(22) and A087600(22).
* The exhaustive comparison through input 325,000,000,000 fixes the next four indices in order: 153373459223, 200773471296, 287096125820 and 300550247303. The first is Sean A. Irvine's [published 23-digit minimum](growth/repdigit-neighborhoods/OEIS_COMPARISON.md). The [23-digit sweep](https://github.com/tharunekam/math-work/actions/runs/47504493574) continues through 447213595499. Two more [verified witnesses](growth/repdigit-neighborhoods/README.md) lie above 325 billion. The cumulative lower bound is 144 distinct inputs. The [canonical 140-member kernel receipt](census/CENSUS150_HOSTED.json) and [axiom-free decimal-word check](census/CHECKED_WORDS_KERNEL.json) record which finite statements have been formalized.

* [Term 138](census/TERM_138.md) gives both triangular indices, the decimal calculation, independent exhaustive search receipts and the exact canonical Lean certificate. Counting zero first, term 138 is 2,240,209,770,490,429,892,560. The prior 137 were established in W109.
* [All 22 completed digit lengths](census/digit-lengths-1-22.csv) and the [canonical Lean checker receipt](census/CENSUS75_HOSTED.json) separate the exhaustive computational counts from the formal membership proof.
* [Independent search implementation and control](census/scan.py) replays the two preceding C++ implementations from fixed Git objects, compares all indices, and verifies every result by an independent exact decimal and integer-square calculation. [Hosted range receipts](https://github.com/tharunekam/math-work/actions/runs/47499889371).

## Complete classifications and effective theorems

| Result | Scope and evidence |
|---|---|
| [Every decimal repdigit index](growth/repdigit-indices/README.md) | Exactly 11 qualifying indices: 1, 2, 3, 4, 6, 7, 8, 9, 11, 33 and 66. The proof covers all lengths, with two independent exact verifiers for its finite certificate. The [all-threes family](growth/repdigit-indices/SharpFamily.lean) also has a checked Lean proof. [Four more repdigit families](growth/repdigit-indices/TerminalDigits.lean) and [sixteen infinite modular exclusions](growth/repdigit-indices/MODULAR_QUADRATICS_KERNEL.json) have separate kernel receipts. |
| [All four slow-output hits in the rational leading cases](growth/RATIONAL_CENTERS.md) | For the three prescribed leading-digit/length combinations and D(T(n))≤n, the only indices over all lengths are 6, 7, 33 and 66. |
| [All slow-output hits below 10^1000](growth/CRITICAL_CENSUS.md) | Two exact enumerations agreeing on each of 24,794 indices with D(T(n))≤n yield just 17 triangular outputs. The largest qualifying index in this subfamily is 816. |
| [Small-output counts](growth/SMALL_VALUES.md) and [effective growth](growth/EFFECTIVE_GROWTH.md) | The number with D(T(n))≤n is of order log N through N. The full set of limiting growth exponents is [1,2]. The papers distinguish explicit bounds from consequences of ineffective Diophantine approximation. [Three kernel-checked decimal lemmas](growth/SmallDigits.lean). |
| [Effective decision for every fixed rational-polynomial family](polynomial/EFFECTIVE_RIGIDITY.md) | A terminating procedure determines all k at which P(10^k) is an integer index with triangular output, as finitely many exceptional exponents and complete congruence classes. The general cutoff may be impractically large. |
| [Obstructions on leading coefficients](polynomial/LEADING_DIGITS.md) | [The base proof](polynomial/RIGIDITY.md) excludes every nonconstant P with a positive terminating leading coefficient. [Independent finite-field witnesses](polynomial/spectrum/README.md) cover all 2,711,052 nonterminating slopes through normalized denominator 1,000. The three zero-leading cases receive separate treatment. |
| [Cubic construction search](polynomial/cubic-families/README.md) | An effective uniform stabilization argument and two independent calculations exclude infinitely many hits on any one of 3,994,002 specified cubic families on those three exceptional leading rays. |
| [All fixed coprime-to-ten moduli](distribution/DISTRIBUTION.md) | D(T(n)) is uniformly distributed modulo each such modulus, including on each fixed index progression, with a power saving. The exact solution indices have density zero. [Modulus-dependent exponent](distribution/MODULUS_EXPONENT.md) and [kernel-checked digital arithmetic](distribution/DigitalCancellation.lean). |

The [secondary-leading-coefficient theorem](polynomial/secondary-leading/README.md) excludes 598,750 of 600,000 parameter pairs for arbitrary degrees and all lower coefficients. The [quantitative counting proof](polynomial/secondary-leading/DENSITY.md) gives O_q(B^0.556) possible fixed-denominator numerators among |t|≤B. The general [near-product obstruction](growth/RationalCenters.lean) was accepted by Lean 4.33.1 with its [axiom receipt](growth/RATIONAL_CENTERS_KERNEL.json).

The [all-powers local analysis](distribution/five-adic/README.md) gives exact finite-prime local densities. The proportion whose decimal difference is triangular over the 5-adic integers is between 0.482106794837900 and 0.482106795012410, with two independent computational proofs of the bounds.

## The registered two-block construction

* [Identity criterion for word templates](polynomial/WORD_TEMPLATES.md) shows why an infinite two-pump triangular construction requires equal widths. The registered existential witness is still missing.
* [The upper-word screen](h2-screen/README.md) excludes primitive periods through 100. The [second complete screen](runs/a087597/periods101-200/RESULT.md) extends that exclusion through 200. The [next complete screen](runs/a087597/periods201-376/RESULT.md) excludes all primitive widths through 376. The [grid certificate](runs/a087597/grid-through-177/RESULT.md) excludes 110 additional nonconsecutive widths. The [general period theorem](h2-no-lift/DECIMAL_WORDS.md) applies to every cyclic decimal word and its absolute differences. The [phase and prime argument](h2-orbits/README.md) and [no-lift strengthening](h2-no-lift/README.md) establish a largest-prime lower bound of 56,598,313 for the joint denominator and an independently verified bound v>509,384,817 on the denominator itself. See the linked W53 work for the earlier parity-specific ingredients.
* [Cross-block congruences](h2-joint/CROSS_BLOCK.md) show that the upper and lower primitive periods agree. [The leading-period transfer](polynomial/PERIOD_OBSTRUCTION.md) relates the obstruction to polynomial-index searches.
* [Centered index lines](centered/CENTERED_REVERSE.md), the [714 exact line exclusions](runs/a087597/denominators-five/), and the [cyclic rise/fall obstruction](runs/a087597/cyclic-turns/) give further restrictions with reproducible checks.

The [fourth Wieferich prime obstruction](h2-no-lift/FOURTH_WIEFERICH.md) eliminates all 252 base-denominator patterns with largest prime 56,598,313. A nonconstant cyclic word whose own and difference denominators are both squares must involve a base-ten Wieferich prime beyond 3, 487 and 56,598,313. The [period-growth theorem](h2-no-lift/PERIOD_GROWTH.md) shows that every cyclic decimal word has primitive period subpolynomial in the joint denominator, irrespective of the square condition.

## Further exact results

* [At most 57 consecutive triangular output indices](distribution/output-indices/consecutive/README.md). Every index from 787 through 843 has an explicit decimal preimage, and two exact verifiers certify the all-index upper bound. This theorem allows arbitrary decimal preimages. The [uniform counting bound](distribution/output-indices/TRANSLATED_INTERVALS.md) applies to every translated progression whose stride is coprime to ten.
* [The exact minimum of the digit transform at every length](growth/layer-minimum/README.md) requires at most 9 candidates at even lengths and 16 at odd lengths. The [24-digit Lean proof](growth/layer-minimum/LayerMinimum24.lean) identifies the unique minimum as 42,242,633,620. The [first 30,279,859,953 input indices](census/layer24-prefix/) and the three low-output bands contained no 24-digit member.
* [Quartic families](polynomial/secondary-leading/QUARTIC_CONTROLS.md) and [constructive walks](polynomial/secondary-leading/CONSTRUCTIVE_WALKS.md) give further finite-hit obstructions, including control families that genuinely satisfy both endpoint square tests.

The catalogue infinitude theorem and its positive block-witness obligation remain open. The compiled finite results and family exclusions are available on this branch. There is no A087597 root submission.

[Canonical problem](https://lefttosolve.com/p/oeis-a087597) · [Prior W109 packet and attribution](https://github.com/tharunekam/math-work/blob/6409cbd5198da6b55915efc5a964dddcf1741651/research/math-fleet/workers/w109/runs/a087597/RESULTS.md).
