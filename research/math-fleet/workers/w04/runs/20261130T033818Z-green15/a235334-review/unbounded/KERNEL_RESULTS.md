# Two A235334 families with unbounded cofactor ratios

Write `A=2u²−1`, `Q=2u²+1`. In each family Lean proves that `Q` is prime whenever `A` is prime and every positive complementary divisor pair of `AQ` has square sum. It also proves that, for every natural `M`, there are parameters satisfying the indicated parameter restrictions for which `M·D<k`.

| Family | Parameter restrictions | `D`, `k` and `u` | Source check | Fresh import |
| --- | --- | --- | ---: | ---: |
| Even | `t≥2`, with all odd primes dividing `t` congruent to 3 modulo 4 | `D=(6t²)²`, `k=(6t+24t³)²+1`, `u=Dk` | 19.935 s | 4.173 s |
| Odd | `d≥3` odd, with all primes dividing `d` congruent to 3 modulo 4, `e>0` odd, `e⁴<2d²` | `D=d²`, `k=(2de)²+1`, `u=Dk` | 27.817 s | 4.572 s |

The ordinary arguments identify `D` with the full 2-power and inert-prime part of `u`. Every prime of the odd cofactor `k` is 1 modulo 4, since `k` is one more than the square of an even integer. Both results concern the original positive divisor-pair premise. The parameter-ratio theorems quantify over the displayed parameter sets. They make no assertion about the frequency of simultaneously prime `A,Q`.

The even source and independent guard checked `A235334Review.largerPrimeOfUnboundedFamily` and `A235334Review.cofactorRatiosUnbounded`. Run `46383800469` at `fe3f6c8cbf3e3aac873a1e7dcf8a06c18486985e` produced artifact `15360480270` with ZIP SHA-256 `616bb5834aaa5413ad38a99575344dde92ae40f1904305a1a979a14588b38dba`. [Actual job](https://github.com/tharunekam/open-math-agents/actions/runs/46383800469/job/141729006095) · [Proof source](A235334Unbounded.lean) · [Literal import guard](A235334UnboundedGuard.lean) · [Independent receipt](kernel-independent-review.json)

The odd source and independent guard checked `A235334Review.largerPrimeOfOddUnboundedFamily` and `A235334Review.oddCofactorRatiosUnbounded`. Run `46386605485` at `8c1bcf377a29fca361a87a9efa364a1574201bf8` produced artifact `15361540812` with ZIP SHA-256 `959e4e0407f16bc678d96a55fdbeedd24586816e3e7c4461969795349482f0ba`. The accepted source removes one redundant tactic after an already closed ratio subgoal in the first attempt. [Actual job](https://github.com/tharunekam/open-math-agents/actions/runs/46386605485/job/141738409274) · [Proof source](two-parity/A235334OddFamily.lean) · [Literal import guard](two-parity/A235334OddFamilyGuard.lean) · [Independent receipt](two-parity/kernel-independent-review.json)

Each of the four declarations used only the audited axioms `propext`, `Classical.choice` and `Quot.sound`. The ordinary arguments give explicit nonvacuous examples with `⌊k/D⌋=547934472` in the even family and `⌊k/D⌋=1156` in the odd family. The example checkers verify the endpoint primes by Pocklington certificates and verify both divisor-pair square sums by integer arithmetic. An additional ordinary argument gives `e⁴≤D³` when `d` is a power of one odd inert prime. The unrestricted registered H2 remains open. [Even example and proof](PROOF.md) · [Odd example and proof](two-parity/PROOF.md) · [Prime-power refinement](two-parity/prime-power-d.md)
