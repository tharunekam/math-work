# A verified infinite family for A235334 H2

Let \(D,k\) be positive integers with \(k\le D\). Suppose every prime divisor of \(D\) is either two or congruent to three modulo four. Write \(u=Dk\), \(A=2u^2-1\) and \(Q=2u^2+1\). If \(A\) is prime and every positive factor pair of \(AQ\) has square sum, then \(Q\) is prime. Neither \(D\) nor \(k\) has to be a prime power, and they may share prime factors.

Lean 4.33.1 kernel-checked this theorem as `A235334Review.largerPrimeOfInertPart`. The original positive factor-pair condition is explicit in its signature. The proof derives the common factor \(2D\) of the auxiliary square roots by induction over the prime factors of \(D\), then uses primality of \(A\) to obtain an integer strictly between zero and \(u\) congruent to \(\pm u\bmod 2D^2\). When \(k\le D\), no such integer exists. [Ordinary descent proof](A235334-prime-smaller-factor-descent.md)

The source compiled in 9.837 seconds with peak memory 6,918,540 KiB. A separately compiled file imported the resulting object and checked the literal theorem in 4.073 seconds with peak memory 6,774,608 KiB. Both compiler processes exited zero and reported exactly `propext`, `Classical.choice` and `Quot.sound`. The successful job ran at `087b143f8fe8aaa968f8a77cf55ec4cbab26f54c`; it supersedes an earlier attempt with a reversed addition-monotonicity lemma. [Successful run 46377680616, job 141708962532](https://github.com/tharunekam/open-math-agents/actions/runs/46377680616/job/141708962532)

| Artifact | SHA-256 |
| --- | --- |
| `A235334InertDescent.lean` | `64cd15d67f11cd7f0bfd8de32e094fab4c260abd600c06a3ed9552a0862a1cc2` |
| `A235334InertDescentGuard.lean` | `6049bcbe6ff08b980153d8910026c423490f4882d23d9ccb43568f23ebb104bc` |

This kernel result covers \(k\le D\). The additional ordinary bound for odd \(k\le8D\) and \(D\ge16\) has its own independently reviewed proof. Unrestricted registered H2 remains open here. The diagnostic records no official catalog acceptance. [Registered reduction](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/oeis-a235334.R1.lean)
