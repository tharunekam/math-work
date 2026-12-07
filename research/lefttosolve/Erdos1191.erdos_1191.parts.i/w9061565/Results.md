# Erdős 1191(i) research results

The universal zero-liminf assertion remains open. For an infinite Sidon set, each represented gap $d>0$ has a unique upper endpoint $b_d$. If, for any $\varepsilon>0$, the differences satisfying $b_d<d^{1+\varepsilon}$ have lower asymptotic density zero, the original Erdős counting-function conclusion holds. In Lean the exact integer test is $b_d^m<d^{m+1}$ for $m\ge1$. Given an arbitrary $\varepsilon>0$, choose $m$ with $1/m\le\varepsilon$ and use inclusion. All six new declarations passed the Lean 4.36.0 compatibility check with zero warnings and the three standard axioms. [Lean theorem](PowerEndpointCase.lean) · [Proof and quantitative bound](PowerEndpoints.md) · [Compiler and source hashes](verification/power-web.json)

The [perfect difference set in the threshold example](EndpointThreshold.md) represents every positive integer. Its early gaps have positive lower density for the square cutoff and zero lower density for every smaller power strictly above one. The power theorem therefore applies to an example beyond the square case.

The finite constructions below bound the dyadic rank optimization problem. The [proof indices and reproduction notes](#the-sparse-difference-case-of-erdős-1191i) give the distinction between compatibility checks, pinned jobs and paper results.

For an increasing finite Sidon ruler whose first mark has index zero, let `d(H)` be the minimum, over all rulers with at least `2^H + 1` marks, of the maximum of `a[2^k] / ((k+1) * 4^k)` for `0 ≤ k ≤ H`. W69 established the relation between unbounded growth of this finite optimum and the upstream problem. Each explicit ruler supplies an upper bound.

| H | Marks | Previous worker upper bound | New upper bound | Binding index k | Distinct unordered sums, including doubles |
|---|---:|---:|---:|---:|---:|
| 11 | 2,049 | 352937/294912 | 57368915/50331648 | 11 | 2,100,225 |
| 12 | 4,097 | 45055/28672 | 1631825/1048576 | 10 | 8,394,753 |

The files in [finite](finite) include both integer lists, their reconstruction parameters, two independent enumeration methods, and collision certificates. These commands independently check the stated bounds and every unordered sum from this directory.

```sh
node verify-sums.cjs finite/h11-114-marks.txt 57368915 50331648 11
node verify-sums.cjs finite/h12-second-exchange-marks.txt 1631825 1048576 12
node verify-sums.cjs finite/h11-x202-marks.txt 16663 14336 11
node verify-sums.cjs finite/h11.txt 149 128 11
node verify-sums.cjs finite/h12.txt 2042241 1310720 12
```

## Rebuilding the horizon-eleven ruler

The best horizon-eleven ruler on this branch attains 57368915/50331648 at its final mark, 57,368,915. Its 1,995 modular marks and 54 exceptional marks give 2,049 in total. All 2,098,176 positive differences and 2,100,225 unordered sums are distinct. Reproduce it with `python finite/h11-x202-replay.py finite/h11-114-parameters.json`. The mark list has SHA-256 `626a0ee9c8c2f210763c24573169b9cdf6852425702dc40601914114609f3281`.

The first horizon-eleven example on this branch achieved 149/128. Its successor replaces 1,638 original coordinates while retaining 407 of the 2,000 marks in the repair described below. It contains 202 and has ninth mark 190. Its single binding scale is k=6, where mark 64 is 33,326. The last mark is 58,484,583. Reconstruct it with `python finite/h11-x202-replay.py finite/h11-x202-parameters.json`. The complete coordinate list, the all-pairs check, and the modular check agree.

[Rebuilt ruler](finite/h11-x202-marks.txt) · [Reconstruction parameters](finite/h11-x202-parameters.json) · [Independent checks](finite/h11-x202-receipt.json)

## Rebuilding the horizon-twelve ruler

Starting from `finite/h12.txt` (SHA-256 `eb5dfa584fd0b5a08a2dec155c47d06d26efe3becfbd514c5b748d6eb7984952`), insert 2,432,691 and 2,907,958. Remove the following 14 old marks.

```text
728682 4595953 13314721 21028013 25815566 32997371 37351183
55601257 60927799 65780848 88068601 130797088 139214967 191306960
```

Extend this seed with the original affine Ruzsa residues (p=4139, g=2, multiplier 8394359, rotation 7125318). Visit every nonnegative lift through 339,828,902 in increasing order, retaining a candidate exactly when all unordered sums remain distinct. Allow repeated residue classes. Sort the final set and retain the first 4,097 marks. This reproduces the complete new ruler byte for byte, including the final line break, with SHA-256 `d2bce941704bcbd63d5159c5e9abcf49ec0563ec42b8c88fbe5ecb26099a21e9`. The last mark is 327,448,291. A direct check of all 8,394,753 unordered sums and an independent modular difference check give the maximum 8984095/5767168 at k=10.

A second exchange from that ruler removes 20,438,780, 50,682,204, 63,795,188, and 81,287,536, and inserts 12,270,128. Apply the same lift rule through 339,762,138. The resulting 4,097 marks reach 1631825/1048576 at scale 10. The direct sum sort and modular difference audit agree. The mark list has SHA-256 `fb9405f4b70c2a15cb815488b7fdb8fac84129de4952d662ba79e221246e48b9`.

```sh
python finite/h12-exchange-replay.py finite/h12.txt finite/h12-exchange.json > /tmp/erdos1191-h12-first.txt
python finite/h12-exchange-replay.py /tmp/erdos1191-h12-first.txt finite/h12-second-exchange.json | cmp - finite/h12-second-exchange-marks.txt
```

## Which gap changes can improve the 149/128 ruler?

Only scale three attains 149/128, at mark 8 with value 298. A positive shortening of one gap can reduce this mark in 290 order-preserving ways. Every one gives different unordered pairs with equal sums. The theorem `H11Obstruction.ordered_improvement_has_collision` verifies the claim for the embedded ruler.

There are exactly 16,979,676,983 order-preserving choices that shorten two distinct gaps and reduce mark 8. `H11TwoCut.two_shift_sum_collision` proves that every such choice creates a collision between different unordered pairs of numerical values. `H11TwoCutCount.cardinality` counts the dependent type of legal choices. Most second cut positions are covered by reusing a first-cut collision across an entire interval. The remaining 71 positions across all first cuts require 2,572 explicit second shifts. The independent checks reconstruct these classifications by different methods.

## How many original marks must change to lower mark 8?

For the 149/128 ruler, the exact minimum is **50** when later coordinates can be freely replaced and the set retains its original size. A lower ninth mark requires a new natural number `x < 298`. There are 290 candidates outside the original ruler. For each candidate the certificate supplies 50 equations involving `x` whose original summands are pairwise disjoint across the equations. Every Sidon repair must delete an original summand from each equation. This argument also allows other marks to be inserted simultaneously. `H11InsertionLower.lower_bound` verifies the 14,500 witness equations in the Lean kernel. The stock Sidon predicate was reproduced verbatim for the Lean 4.36 web check. The proof uses `propext`, `Classical.choice` and `Quot.sound`.

Sharpness is witnessed at `x = 202`. The 50 listed deletions preserve all eight earlier marks. Adding 202 yields a 2,000-mark Sidon ruler with ninth mark 202. The independent verifier checks all 2,001,000 unordered sums of the edited ruler. To restore cardinality, append 49 marks, each greater than twice the previous maximum and greater than all original marks. Each such step preserves the Sidon property. The construction only optimizes the ninth mark. With these particular retained marks, all 1,475 possible additions needed to repair the old rank-16 cap at 1,490 already cause a collision.

The generating program uses NumPy. The following independent verification uses the Python standard library and the explicit integer certificates.

```sh
cd finite
python h11-insertion-check.py h11.txt h11-insertion-packing.csv h11-insertion-delete.txt
python h11-repair-saturation.py
```

[Disjoint collision rows](finite/h11-insertion-packing.csv) · [Deletion witness](finite/h11-insertion-delete.txt) · [Numerical verification](finite/h11-insertion-receipt.json) · [Rank-16 obstruction](finite/h11-repair-saturation-receipt.json)

## Verifying the modular construction

Undo the affine transformation modulo p(p−1). On the Ruzsa core, an index j has field coordinate g^j. A fixed positive integer difference has exponent difference d and field difference v, so its lower field coordinate u satisfies u(g^d−1)=v. For a nonzero core step the coefficient is invertible, and retaining one mark per exponent makes the ordered core pair unique. The general statement and affine decoder are in [RuzsaDecoder.lean](finite/RuzsaDecoder.lean). The independent [modular verifier](finite/ruzsa-check.py) checks the exceptional pairs for each concrete ruler and recovers every possible conflicting core pair via the formula. For the rebuilt horizon-eleven ruler it checks 103,173 exceptional differences. For horizon twelve it checks 448,551. The numerical checks and the general Lean theorem have separate receipts. For the original 149/128 ruler, `H11RuzsaCore.core_isSidon` and `core_ncard` additionally prove that the 1,988 explicit core marks form a Sidon set. This accounts for 1,975,078 of its positive differences. [Concrete modular core](finite/H11RuzsaCore.lean)

## Which prefixes extend indefinitely?

For every fixed integer cap coefficient D and initial length m, `RankPrefixStabilization.projected_sets_stabilize` proves the existence of one finite horizon beyond which every admissible m-prefix extends to an infinite Sidon ruler under the same dyadic caps. Different completions may change every later coordinate. The proof extends W69's compactness argument and gives no numerical bound on the stabilization horizon. For any fixed D and prefix length m admitting an infinite ruler, minimizing the sum of the first m coordinates yields an infinite witness with an additional property. Beyond some finite horizon, any ordered, cap-preserving competitor that lowers one of those m coordinates and raises none of them must exhibit two distinct unordered index pairs with equal sums. The later coordinates can change arbitrarily. Lean 4.36 checked this criterion with the three permitted axioms. Proving that for each D a finite horizon admits no ruler remains the missing step.

[Lean sources for the two-cut proof](finite/H11TwoCutValues.lean) · [Exact cardinality](finite/H11TwoCutCount.lean) · [Prefix extension](RankPrefixStabilization.lean) · [Compatibility audit](verification/two-cut-web-lean.json) · [Initial research notes and prior work](Research.md)

## Simultaneous minimality of every finite prefix

If an infinite capped Sidon ruler exists at a fixed coefficient, a single infinite ruler minimizes all its prefixes in lexicographic order. For every prefix length there is a horizon beyond which each finite capped Sidon ruler that agrees up to an index has an equal or larger value at that index, regardless of its later coordinates. Thus cofinally many finite improvements of a bounded prefix for every infinite candidate would rule out that coefficient. Proving the existence of such improvements for every coefficient remains open. Both declarations in [RankLexObstruction.lean](RankLexObstruction.lean) were checked in Lean 4.36.0 with only `propext`, `Classical.choice` and `Quot.sound`.

## Exact repair costs for the 149/128 ruler

For each of the 290 missing naturals below 298, the complete [repair profile](finite/h11-exact-repairs.csv) gives the minimum number of old marks to delete before insertion. The unique minimum is 50 at 202. The unique maximum is 88 at 185. Protecting every old mark below the inserted mark makes 53 of the 290 insertions impossible and increases the minimum in 12 other cases. The [matching algorithm](finite/h11-exact-repairs.py) and the [independent hitting-set checker](finite/h11-repair-profile-check.py) agree in every case. These are properties of the specific 2,049-mark ruler.

The [hosted verification](https://github.com/tharunekam/math-work/actions/runs/47729321354) checks 70 named declarations, using independent kernel processes for the large finite arithmetic tables. The four pinned runs are recorded in the [diagnostics index](verification/diagnostics.json). Their results are pending.

## Earlier finite difference bound

If the counting function of a Sidon set is at least `c * sqrt(x/log x)` for every sufficiently large integer x, the lower asymptotic density of its positive differences is at least `c^2/(16 log 4)`. Thus the infinite conjecture holds for Sidon sets whose positive differences have lower asymptotic density zero. The explicit inequality for a finite Sidon set and its block counts was checked by Lean 4.36.0. The argument passing to the lower limit is given in the [mathematical note](DifferenceDensity.md). The positive-density case remains open.

[Finite Sidon difference budget](FourfoldSidonBudget.lean) · [Block pair injection](SidonBlockCounting.lean) · [Energy estimate](DifferenceDensityBudget.lean)

## The sparse-difference case of Erdős 1191(i)

For a Sidon set A let D(W) be the number of represented positive differences strictly below W. If D(W)/W has lower limit zero, the exact extended-nonnegative-real lower limit in the registered problem equals zero. This is proved in [SparseDifferenceCase.lean](SparseDifferenceCase.lean) under the integer formulation `∀ C N, ∃ W ≥ N, C * D(W) < W`. It uses the original W69 [dyadic rank density lemma](dependencies/W69Density.lean), copied byte for byte from Git blob `34a34839b43c963a9bd5837c237a874d02e28e61` on the W69 branch.

More explicitly, if an infinite increasing Sidon ruler obeys the rank cap with integer coefficient C, then for every sufficiently large W its represented differences satisfy `W ≤ 1536 * (C+1) * D(W)`. The combined proof of both the all-width inequality and the sparse-difference lower-limit theorem checked in Lean 4.36.0 with zero warnings and errors. The axiom audits listed only `propext`, `Classical.choice`, and `Quot.sound`.

[Actual finite block count](ConcreteSidonBlocks.lean) · [All-width transfer](RankDensityTransfer.lean) · [Capped Sidon sequences](CappedSidonDifferences.lean)

A [separate paper argument](localized-difference-density.md) shows that a hypothetical counterexample must have positive lower densities of differences with their representing pairs in every interior polynomial band of exponents between one and two. The [finite quadratic and logarithmic estimates](DifferenceDensityProfile.lean) were also checked in Lean. The earlier W69 paper estimate gives a stronger unrestricted density constant. No proof of the unrestricted conjecture follows from these estimates.

For one-mark insertions, the [exact matching formula](finite/SidonRepairMatching.lean) and [equivalence between covering collisions and an actual Sidon repair](finite/SidonRepairEquivalence.lean) were checked in Lean 4.36.0 with the same axiom policy.

The [direct lower-density corollary](SparseDifferenceCase.lean) also states the hypothesis as `liminf (ENNReal.ofReal (D(W)/W)) = 0`. The terminal theorem and its actual infinitely many widths were checked without additional assumptions on how quickly the sparse widths occur. The earlier registered sparse-difference child already has an [upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/b7e603a0006e5e09eeffd79b77255eb1c09f421c/proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R1.H1.lean). Its eventual upper-density hypothesis differs from the lower-density hypothesis here.

## Finite changes to perfect difference sets

If an infinite Sidon set S represents every positive difference, any Sidon set T containing all but finitely many elements of S is a subset of S. In particular no deletion of finitely many old elements permits adding a missing mark. The [rigidity theorem](finite/SidonPerfectDifferenceRigidity.lean), the [general finite-repair criterion](finite/SidonFiniteRepairCriterion.lean), and a [double-counting bound on the number of hard insertions](finite/SidonRepairDensity.lean) all passed the compatibility audit. The [density deduction](finite/RepairDensity.md) is a paper argument.

[Verification record and source hashes](verification/difference-density-web.json)

## Differences represented before their own squares

For a represented positive difference d, write a<b for its unique pair. The [early-representation theorem](EarlyDifferenceCase.lean) proves the registered zero lower limit whenever the differences with `b < d²` have lower density zero. This allows every positive integer to be represented. A [construction and proof](EarlyDifferences.md) give a perfect difference set satisfying the hypothesis. For any infinite Sidon sequence obeying the cap with integer coefficient C, the [quantitative bound](EarlyDifferenceDensity.lean) forces at least `W/(3072*(C+1))` such differences below every sufficiently large W. Both Lean theorems passed the 4.36.0 compatibility kernel with zero warnings and errors and only `propext`, `Classical.choice`, and `Quot.sound`. The unrestricted case allows a positive lower density of these representations.

[Stock sparse-difference and finite-rigidity run](https://github.com/tharunekam/math-work/actions/runs/47731711103) · [Stock finite-insertion run](https://github.com/tharunekam/math-work/actions/runs/47729321354)

## Scope of the square cutoff

A complementary [perfect-difference-set construction](AllWidthEarlyCoverage.md) has positive lower density of differences represented before their own squares at **every sufficiently large width**, yet its critical counting function has lower limit zero. It has arbitrarily large empty polynomial bands for both endpoints. The proof fixes the growth rate between consecutive quadratic blocks and counts same-bin differences, with explicit constants.

The [concrete polynomial-band theorem](ConcreteSidonBands.lean) bounds actual pair counts of truncated Sidon sets. The [hard insertion density theorem](finite/SidonRepairLiminf.lean) compares lower asymptotic densities for every fixed deletion budget. These complement the endpoint and perfect-difference results. The unrestricted problem still requires control of sequences with positive lower density of early differences and sustained critical counting growth.

For this construction the quadratic cutoff is sharp. Every fixed positive multiple of the square still gives positive lower density, while every subquadratic cutoff gives lower density zero. For each exponent strictly between one and two the upper density is at least 1/16. See [the cutoff calculation](EndpointThreshold.md).

The [unique-minimum certificate](finite/unique-minimum/README.md) gives 289 additional disjoint collisions and independently verifies that 202 is the only missing mark below 298 whose insertion can be repaired with 50 deletions. The Python verifier checks both the lower certificates and the repaired ruler; its candidate Lean uniqueness proof still awaits a kernel run.
