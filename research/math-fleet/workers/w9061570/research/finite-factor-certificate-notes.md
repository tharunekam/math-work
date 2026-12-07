# Finite factor certificates

`FactorChoiceChecker.lean` defines rows of possible prime-exponent blocks together with exact rational gain bounds. Its kernel-checked soundness theorem proves that a successful Boolean check excludes every allowed selection, including each omitted-prime option. The pruning test compares the entire remaining gain product against the current encoded value plus one. Its denominator is proved positive before cancellation.

`CubeSupportCertificate.lean` covers all twelve primes at most 37 and every exponent from 3 through 33, with omission also permitted. Both concrete row validity and the complete Boolean search passed native Lean 4.33.1 with empty axiom closures. The resulting universal no-fixed-point theorem has only propext and Quot.sound. This finite theorem is stated for the explicit block model. The original registered factorization definition is a remaining bridge.

The same checker supports the square case. Its initial unpartitioned exponent-two case exited unsuccessfully with empty output at the 512 MiB setting. The original wrapper did not retain that return code. A second attempt with a 1536 MiB setting recorded SIGKILL, status −9. The wrapper now records every failed command and status. A later cold rebuild of the already accepted cube source also received SIGKILL. The earlier successful exact-source cube receipt is preserved alongside that failure.

The square generator now partitions the finite tree and assembles parent checks from independently verified child theorems. Trivial branches remain inside their parent. The generator and its exact plan are archived before further kernel runs. The complete square certificate is still under verification.

The optimized inverse-period implementation independently reproduced all 83 earlier complete records, including 2,917,075 exact denominators and 8,444,038 permitted-width candidates. Every record matched and all encodings were absent. Period 84 onward remains in progress.

The attained-prefix-gain terminal-square verifier passed a positive control with one genuine integer solution and a composite terminal base. It reproduced all 148,747 tested discriminants in the million-and-higher interval, and all 35,636,702 discriminants in the 100,000–999,999 interval. The latter used 3,908,911 suffix states and 690 optional primes. These are exact arithmetic receipts separate from the Lean certificates.

The first partitioned square branch has now passed the kernel with an empty axiom closure. Its record includes the exact local dependency source and object hashes. The current plan contains 1,184 modules, with 834 nontrivial leaves and at most 3,979 evaluated nodes per leaf. Trivial checks are closed within their parent modules. The remaining branches are being checked sequentially.
