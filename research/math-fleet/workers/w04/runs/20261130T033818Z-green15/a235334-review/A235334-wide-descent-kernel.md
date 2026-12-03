# A235334 H2 for odd cofactors up to eight times the inert part

Let \(u=Dk\), where \(D\ge16\), \(k\) is a positive odd integer with \(k\le8D\), and every odd prime divisor of \(D\) is congruent to three modulo four. Write \(A=2u^2-1\) and \(Q=2u^2+1\). If \(A\) is prime and the sum of every positive complementary divisor pair of \(AQ\) is a square, then \(Q\) is prime.

The Lean theorem \(\texttt{A235334Review.largerPrimeOfInertPartWide}\) quantifies over all such \(D,k\). In particular, neither parameter has to be a prime power, and coprimality is unnecessary. Its descent derives positive \(g<17\) with \(g\equiv1\bmod8\). The remaining possibilities are one and nine. In both cases a second square would have to lie strictly between consecutive integer squares. [Ordinary descent proof](A235334-prime-smaller-factor-descent.md)

Lean 4.33.1 compiled the full source in 21.422 seconds. A fresh file imported the resulting object and checked the literal statement in 4.374 seconds. Both processes exited zero and reported exactly `propext`, `Classical.choice` and `Quot.sound`. Their peak memory figures were 7,058,104 and 6,776,100 KiB respectively. The run used commit `6656599783893b73f9d8f287264aff6bd77e4bef`. [Verification run 46380552886, job 141718355784](https://github.com/tharunekam/open-math-agents/actions/runs/46380552886/job/141718355784)

| Object | SHA-256 |
| --- | --- |
| Full Lean source | `d18f6d15c6dca8ed18409ac60caeb0a62b301278a7f984c9fd09cf7ead783a62` |
| Independent import guard | `4c4523b0dbcb9d89021fdecdf7797cbce2a9eb679877ac26f981c3c293b1395f` |
| GitHub Actions artifact 15358168665, 1,604,916 bytes | `aac27e58f1e01320859613bda6a96d17eab7c6db0e763bd4757c69f50bd12618` |
| Raw assembly receipt | `4d5d5b959e7977413fa06691b047b337f3802efa5afb713f3781bbfaaafbc24d` |
| Compiled Lean object, 4,694,968 bytes | `a9edd7411f0fd2b1dc63a74e8e819c6619f1c4ddbd55f515375b957326dbed51` |

The previous proof for arbitrary positive \(k\le D\) remains available. Unrestricted registered H2 remains open here. These diagnostic kernel results carry no official catalog acceptance. [Earlier kernel proof](A235334-inert-descent-kernel.md) · [Registered reduction](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/oeis-a235334.R1.lean)
