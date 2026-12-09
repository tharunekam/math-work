# Erdős 1052, short Y support with 10747903 absent

Session `sess-20261209-0503-6ed6` leaves realizability of this branch open. All paths below are relative to the root of the swarm branch. The current work concerns the repeated-41 support model. The registered unrestricted Erdős 1052 statement still requires an independent proof.

## Assumptions and conclusions

`Support26407PredecessorForcing.Support V u v seed` requires distinct ordinary primes other than 2 and 41, both exceptional factors at least 2^64, the ordinary-prime closure and unique-supplier conditions, the binary seed conditions, the ordinary square-freeness condition and the Euler balance. The short starting list is `Support26407PredecessorConclusion.initial .y`.

| Hypotheses | Checked conclusion | Module in `lemmas/` |
|---|---|---|
| Short Y support | At least 22 ordinary primes and at least one of 90424351, 85983067, 69291967, 177507853 | `Support26407YNinthAll` |
| Short Y support and 10747903 absent | The named 34-prime core is contained in V and 11005767103 is absent | `Support26407BCDEFullChain` |
| Same | Exactly one of 92594535421, 137437872127, or 225618225631 occurs, with five necessary two-prime continuations | `Support26407BCDEBeyondFivePairs` |
| Same | At least 42 distinct ordinary primes | `Support26407BCDEBeyondFortyTwo` |
| Same, with u = 2^a, v = 41^b, seed = a | At least 42 ordinary primes, a ≥ length(V) + 198, a ≥ 242, b ≥ 21 | `Support26407BCDEBeyondPhysicalPowers` |
| Any physical support with u = 2^a and v = 41^b | For N = product of (p+1) over ordinary p, a = v₂(N) and b = v₄₁((2^a+1)N). Two such supports with equal N have identical exceptional exponents and the same ordinary primes up to permutation. | `Support26407BCDEBeyondExactExponents`, `Support26407BCDEBeyondNumeratorInjective` |

## Exact finite support exclusions

The explicit 43- and 47-prime lists on the 92594535421 branch satisfy the tested ordinary-prime structure and rational balance. They admit no positive integer exceptional factors. A physical superset of either requires an additional ordinary prime. See `Support26407BCDEBeyondPWindowIntegerExtensions`.

The two 43-prime depth-seven lists under 137437872127 and 289075604863 are excluded as complete physical supports for every ordering. Their exact binary exponents would have to be 306 and 338, respectively. Substituting the forced binary power into the Euler equation yields a failed integer divisibility test for the other exceptional factor. See `Support26407BCDEBeyondExactPhysicalResiduals`. The reusable test is `Support26407BCDEBeyondExactPhysical.reject`.

## Remaining mathematical work

Existence of an arbitrary finite physical support on any surviving branch remains open. The finite-support exclusions above allow larger supersets. The 42-prime proof exhausts extensions by at most five additional primes after its seven 36-prime cores. The depth-six numerical run left two terminal lists, each containing a repeated prime, 231034880786431 or 1481512583167. For a deeper bound, use freshness of the next prime to eliminate these nodes and certify the cases beyond the current enumeration limit. In particular, a bounded search through depth seven cannot by itself discharge the unrestricted row.

For the 225618225631 branch, 451236451261 is forced and at least one of 740756237461, 1481512583167, and 289075604863 occurs. The first option forces 370378118731, excludes 289075604863, and requires a further ordinary prime above 1299476048525. See `Support26407BCDEBeyond925RThirdConsequences` and `Support26407BCDEBeyond925R740`.

The numerical records alongside this handoff are leads for future checks. The files under `lemmas/` and their stock Lean and kernel receipts give the proved statements. The 91-module numerical proof package is `depth-five-sources-and-checkers.tar.gz`. For individual physical modules, see the matching JSON receipts in this directory.

## Source-only verification

The final physical-powers theorem and its 302 transitive project imports were rebuilt from an empty project object directory at commit `3df999705503e7d77be68de9e654932a839c8b80`. All 606 strict compiler and independent kernel commands succeeded. The four final finite-support and exponent modules were then rebuilt from `cb231691f23ffacb84ecc0e26e9446f7896fadcb` in that directory after rechecking every shared source blob and object hash. The combined receipts cover 307 modules and 614 successful commands.

The receipt files in this directory are `physical-powers-full-replay-summary.json`, `physical-powers-full-replay.json.gz` and `physical-endpoints-replay.json`. The original compressed whole-graph receipt has SHA-256 `c8e31d2a5b2cb8c3abedbc413a2f5d8efda8509f79c0972174cbaff5da6fc4f7`.

For an independent sequential reproduction, put the stock Lean 4.33.1 distribution on PATH and use a checkout of the recorded public commit. From the root of that checkout, run the existing general source-only verifier.

```bash
python3 verification/erdos1052/support-26407-predecessor/session-54a9/replay_checkout.py \
  . Support26407BCDEBeyondPhysicalPowers /tmp/replay-physical-powers
python3 verification/erdos1052/support-26407-predecessor/session-54a9/replay_checkout.py \
  . Support26407BCDEBeyondNumeratorInjective /tmp/replay-support-injectivity
python3 verification/erdos1052/support-26407-predecessor/session-54a9/replay_checkout.py \
  . Support26407BCDEBeyondExactPhysicalResiduals /tmp/replay-exact-residuals
```

Each command rebuilds its source closure independently. The exact module-specific commands and their complete output streams are also retained in the JSON receipts. All exclusive session claims were released on the shared branch.
