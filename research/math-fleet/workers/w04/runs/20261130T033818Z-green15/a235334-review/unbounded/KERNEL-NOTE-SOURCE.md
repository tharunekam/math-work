# A235334 polynomial family and unbounded cofactor ratios

Lean 4.33.1 verified two statements for a parameter family in A235334. Take a natural number \(t\ge2\) whose odd prime divisors are all \(3\bmod 4\). Write
\[
D=(6t^2)^2,\qquad k=(6t+24t^3)^2+1,\qquad u=Dk,
\quad A=2u^2-1,\quad Q=2u^2+1.
\]

* **Prime larger factor.** If \(A\) is prime and \(a+b\) is a square for every pair of positive naturals with \(ab=AQ\), then \(Q\) is prime. The declaration is `A235334Review.largerPrimeOfUnboundedFamily`.
* **Unbounded ratios.** For every natural \(M\) there is such a \(t\) with \(MD<k\). The proof takes \(t=2^{M+1}\). The declaration is `A235334Review.cofactorRatiosUnbounded`.

The first theorem is an implication on this parameter family. The second quantifies over its admissible parameters. How often both normalized factors are prime and the unrestricted H2 for arbitrary \(u\) remain open here. A separately checked recursive primality certificate gives an instance at \(t=5852\) with both normalized factors prime and \(\lfloor k/D\rfloor=547{,}934{,}472\). [Ordinary proof and certificate](../finite/a235334-unbounded/PROOF.md)

The hosted run at commit `fe3f6c8cbf3e3aac873a1e7dcf8a06c18486985e` used formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and the original statement blob `32d17c25249dd937b0095d3c7b3f06daf1cb765d`. Both processes printed each declaration at its complete literal type and reported the same three axioms, `propext`, `Classical.choice` and `Quot.sound`. [Run 46383800469, job 141729006095](https://github.com/tharunekam/open-math-agents/actions/runs/46383800469/job/141729006095)

| Stage | Exit | Wall time | Maximum resident set |
| --- | ---: | ---: | ---: |
| Compile source and check both declarations | 0 | 19.935 s | 7,107,932 KiB |
| Fresh import and check both declarations | 0 | 4.173 s | 6,777,304 KiB |

| Artifact | SHA-256 |
| --- | --- |
| Source, 47,383 bytes | `fe7f8d3416755bbe40aaec1294dba23d917351b85e695b5014178241814cb3c4` |
| Fresh import and literal guards, 772 bytes | `8460f11dc6ffd34f39a639407c272eb400c3253e0e4a132d9ccf17f6436c131c` |
| GitHub artifact 15360480270, 2,058,091 bytes | `616bb5834aaa5413ad38a99575344dde92ae40f1904305a1a979a14588b38dba` |
| Compiler receipt, 3,999 bytes | `6af24925f467336e36db7913d580ce276e5e1b611adb1d2fb82140dc7c25eb15` |

The artifact retains both raw compiler logs, both resource reports, source, guards, compiled object and receipt. Its archive digest matches the GitHub Actions artifact digest. The receipt records official catalog acceptance as false. [Verification artifact](../checkpoint/A235334-unbounded-family-verified.zip) · [Compiler receipt](../checkpoint/unbounded-family-artifact/result.json)
