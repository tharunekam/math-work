# A235334 for an odd two-parameter family

Let \(d\ge3\) be odd with every prime divisor congruent to \(3\bmod4\). Let \(e\) be any positive odd integer with \(e^4<2d^2\). Put \(D=d^2\), \(k=(2de)^2+1\), \(u=Dk\), \(A=2u^2-1\) and \(Q=2u^2+1\).

Lean 4.33.1 verified both of the following statements.

* If \(A\) is prime and \(a+b\) is square for every positive factor pair \(ab=AQ\), then \(Q\) is prime. The declaration is `A235334Review.largerPrimeOfOddUnboundedFamily`.
* For each natural \(M\) there exist admissible \(d,e\) with \(MD<k\). The proof supplies \(e=3^{M+1}\) and \(d=e^2\). The declaration is `A235334Review.oddCofactorRatiosUnbounded`.

For composite \(Q\), descent would produce a positive integer \(g\) satisfying \(4D^2g<k^2+16\) and \(g-k^2=8D j(sk+Dj)\) for integers \(j\) and \(s=\pm1\). Because \(D,k\) are odd, \(j(sk+Dj)\) is even, so \(g\equiv k^2\pmod{16D}\). For these parameters the least positive residue is \(8D+1\), while the size bound gives \(g<8D\). A separate recursive primality check shows that \(d=501\), \(e=17\) satisfies both premises with \(\lfloor k/D\rfloor=1156\). The unrestricted A235334 H2 remains open here. [Ordinary proof and certified integers](../finite/a235334-unbounded/two-parity/PROOF.md)

Both the source and a fresh file importing its compiled object checked the complete literal types of both declarations. Each printed exactly `propext`, `Classical.choice` and `Quot.sound`. The toolchain used formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [Run 46386605485, job 141738409274](https://github.com/tharunekam/open-math-agents/actions/runs/46386605485/job/141738409274)

| Stage | Exit | Wall time | Maximum resident set |
| --- | ---: | ---: | ---: |
| Compile source and check both declarations | 0 | 27.817 s | 7,110,328 KiB |
| Fresh import and check both declarations | 0 | 4.572 s | 6,777,196 KiB |

| Artifact | SHA-256 |
| --- | --- |
| Source, 48,721 bytes | `61cc14f4b891bf4d02cadeef0d5f1aac99022afe77189c492d52c9a31eb79f28` |
| Fresh import with two literal guards, 774 bytes | `905e9d617df6600f2af70352b232a5f32a30cbed84dbcc9e00672b3eae3b6847` |
| GitHub artifact 15361540812, 1,958,976 bytes | `959e4e0407f16bc678d96a55fdbeedd24586816e3e7c4461969795349482f0ba` |
| Compiler receipt, 4,057 bytes | `ff857e476c036c064f66e2c9a778a046ac584616b32692a5240dd00f922cd171` |

The source run at commit `8c1bcf377a29fca361a87a9efa364a1574201bf8` follows an initial compile error from a redundant tactic after Lean closed the prime-support goal. Removing that line was the entire source correction. The artifact digest, both exact source files, compiled object, both compiler logs and both resource reports were checked against the hosted run. The receipt records official catalog acceptance as false. [Verification artifact](../checkpoint/A235334-odd-family-verified.zip) · [Compiler receipt](../checkpoint/odd-family-artifact/result.json)
