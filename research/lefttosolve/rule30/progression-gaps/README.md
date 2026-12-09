# Uniform gaps in singleton first-wrap agreements on arithmetic progressions

Write G(h) for equality of the genuine Rule 30 singleton center bit at time 2h and the origin bit after 2h ticks on the ring of circumference 2h, started from a singleton. Let d=2^r u with u positive and odd, K=2^r and Q=2^(2K−1−r). For every starting half-size a≥K, there is an index 0≤j<Q such that

**G(a+(j+cQ)d) fails for every c≥0.**

In particular every Q consecutive samples of this progression include a disagreement. The bound is uniform over all odd u and starting residues. At r=0 the bound is two samples. This statement holds at every valuation. It allows Q to grow with r.

## The congruence in the actual Rule 30 front

The existing [PredecessorGaps.lean](../first-wrap/PredecessorGaps.lean) proves that the predecessor of a returned singleton prefix is black on the entire returned prefix, and that a sufficient tested odd column excludes agreement. [PersistentPhases.lean](../first-wrap/PersistentPhases.lean) proves that the true right-front prefix through column j has period dividing 2^j. The sharper congruence used here follows from those lemmas. If 1≤t≤K, t≤h and h+t is divisible by 2^(2K−1), then G(h) fails. Indeed, at time h+t the whole front through column 2t−1 has returned to its singleton initial data. At time h+t−1 that odd column is black, violating its necessary agreement test. In particular taking K=t=1 excludes every odd half-size.

To find the missing class, take t=K−(a mod K) and v=(a+t)/K. Since u is odd, some j<Q solves v+ju=0 mod Q. Therefore a+(j+cQ)d+t is always divisible by KQ=2^(2K−1). This proves the displayed conclusion.

## Multiple prescribed offsets

The same progression contains one finer residue class on which any finite list of translated tests fail together. The number of offsets and r bound the index period uniformly, even when the offsets themselves are far apart. Let b₀=r, and iterate bᵢ₊₁ = 2·2^{bᵢ}−1. For n prescribed nonnegative offsets and a≥2^{bₙ}, some j<2^{bₙ−r} has the following property for all c≥0 and all offsets s:

**G(a+(j+c·2^{bₙ−r})d+s) fails.**

Apply the one-offset result to a+s, keeping a single progression of indices with step 2^{b₁−r}. Its physical step now has valuation b₁ and the same odd part u. Repeat on each remaining offset. Passing to a subprogression preserves every earlier rejection. The age assumption pays all n applications. For fixed offsets an alternative implementation can often use a much smaller modulus by taking K=t individually. The included program checks the resulting congruence and the coefficient at every step. In particular every finite union of fixed translates of the actual agreement set misses a set with bounded gaps arbitrarily far along each progression.

The same conclusion has a dyadic phase interpretation. [DiagonalOrigin.lean](../first-wrap/DiagonalOrigin.lean) identifies the reversed singleton profile with the initial pair having all A sites white and only B₀ black. At forward time t>0 its first-track site t is black by [SectionPulse.lean](https://github.com/tharunekam/math-work/blob/937b785f48cba0703adcb20cbd8a9f678bb74472/research/lefttosolve/rule30/first-wrap-section/SectionPulse.lean). Hence the closed set of dyadic time phases with all A sites white misses every positive integer, which is dense in the dyadic integers. It is nowhere dense. This is the forward update phase. Physical half-size h corresponds to phase −h. Empty interior permits positive Haar measure. The signed singleton center-frequency estimate remains open.

## Checks

Run `node progression.js` to regenerate the arithmetic and physical tests. Independent packed-bit evolution compares the unwrapped singleton and its actual ring for all 512 positive half-sizes through 512. It finds agreement only at half-size 4 and checks 341 congruence-forced disagreements. The modular part tests 511 starting classes and 2,555 odd-index lifts, including multiplier 203. The Lean source states the uniform one-offset and multiple-offset results for arbitrary naturals and arbitrary orbits satisfying the singleton rule law.

Run `python3 check.py` using Lean 4.33.1 to rebuild the imports from source and audit the four declarations. The dedicated native replay is tracked in [workflow 47912038987](https://github.com/tharunekam/math-work/actions/runs/47912038987).

Combining the checked singleton frontier estimate with the earlier returned-prefix criterion gives a run of log₂ N − O(log* log N) consecutive disagreements in every sufficiently long length-N window. An offset span D also gives a common-class exponent D+2ʳ+O(log*(D+2ʳ)). [Exact integer bounds and source references](RECORD-WINDOWS.md)

Three equally spaced first-wrap tests also determine a finite temporal graph. When its recurrent components are simple cycles, every length-N interval contains at most polynomially many true triples in log N. This criterion is independently sufficient for zero correction density if it holds at arbitrarily high dyadic valuations. The exhaustive intrinsic graph census covers lags 1 through 22. [Three white columns and the quantitative count](TRIPLE-CORRIDORS.md)
