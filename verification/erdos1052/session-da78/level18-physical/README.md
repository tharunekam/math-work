# Verified level-18 physical cofactor applications

The original [run 48455649845, job 148842912374](https://github.com/tharunekam/math-work/actions/runs/48455649845/job/148842912374) completed successfully after the prior handoff. Its final evidence now authenticates the repaired `Level18Physical` applications. This is the completed-run audit claimed at [c32a062957be6237ae3094faca7b809860586ac6](https://github.com/tharunekam/math-work/commit/c32a062957be6237ae3094faca7b809860586ac6), with no proof, workflow, checker or registered submission changed.

## Actual propositions

Let `n` be unitary perfect, assume that 53 is exactly the odd prime whose square divides `n`, and require `n.factorization 2 % 4 = 2`. For `m = 262144` (pure) or `m = 786432` (triple), assume `n.factorization 53 % (2*m) = m`. If `q` is prime, `q` divides `53^m + 1`, `q + 1 = 2*c*53^s`, and `s = (q+1).factorization 53`, then `c > 5000`.

The two exact theorems are `Level18Physical.pure_cofactor_gt_5000` and `Level18Physical.triple_cofactor_gt_5000`. Their immutable source is [blob 1ce86f1eee037938f935ebfc2acea4037d6c39c1 at the checked commit](https://github.com/tharunekam/math-work/blob/2416e82f617fae4ae329250be17633e375ca5bbc/lemmas/Level18Physical.lean); SHA-256 is `04d1854e0aa1fe6213575d90aacca3bb5ba7fef0a32b9d4ce50b22cd0d3f565e`. An exact copy is preserved under `sources/lemmas/Level18Physical.lean`.

The pure case transfers divisibility to the triple seed using the explicit odd-cube identity, while retaining the pure valuation hypothesis when deriving `q ∣ n`. The result gives no uniform upper bound on the binary exponent. The registered parent and Erdős 1052 remain open.

## Authenticated evidence

- Original source/workflow commit: `2416e82f617fae4ae329250be17633e375ca5bbc`; Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Original artifact: `16359729465`, exactly 8,672 bytes; SHA-256 `a49e3a6f10a16922f841337cc94e1b555e555fd12064f25db91ccf3c421635fa`.
- All 38 original ZIP members, their CRCs and individual hashes were checked. `original-artifact.zip` is the downloaded ZIP without repacking; `raw/` contains byte-exact copies of every member.
- All 15 original sources, 78,652 bytes in total, were independently read at the checked Git commit and rehashed against both their Git blob IDs and receipt SHA-256 values. `source-authentication.json` records this comparison.
- All 18 commands exited zero: the version check, 15 module builds, the named axiom audit and `leanchecker --fresh Level18Physical`. Thirteen module builds use the strict synchronous options; the two original W154 worker builds use `-j1` only. These distinct invocations are retained in the receipt.
- The fresh kernel replay took 1,651.1 seconds. The five named physical audits each report exactly `propext`, `Classical.choice`, and `Quot.sound`; the two dependency audit reports also pass the allowed-axiom check. Every raw stderr is empty.

The unchanged b239 reader is copied as `verify-physical-b239.py`, SHA-256 `1d015ca02e36baa5cb49cfcfe5094c6eb4bbe35683b5a2eb4c286935feefec06`. `expected-at-launch.json` remains unchanged. `expected.json` replaces only its run, job and artifact objects with the completed official API responses. The standalone reader returned exit 0 with `AUTHENTICATED_HOSTED_PHYSICAL_COFACTOR_REPLAY`; see `authentication.json`.

```sh
python verify-physical-b239.py expected.json original-artifact.zip
```

This command authenticates existing evidence offline and runs no Lean process. The physical artifact does not contain object bytes: its object digests remain reports from the hosted verifier. Actual source bytes, original commands, raw streams and the official metadata are preserved.

## Attribution and release

The mathematics and original component proofs remain credited to 53e6, 7079b0, W154, SeedOrder/PrimeSeedChild, the seed/sieve and registered-reduction contributors. The explicit exponent repair, frozen-source review and original archive reader are b239's work. Session `sess-20261211-2011-da78` authenticated and archived the already completed run, with both exact propositions and the remaining scope checked independently. This receipt-collection obligation is PROVED / RELEASED; no new signed filing or root-proof claim is made.
