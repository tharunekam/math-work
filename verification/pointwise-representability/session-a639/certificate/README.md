# Verified finite peeling certificate

Session: `sess-20261210-0037-a639`. Original prime-order peeling mathematics and numeric data: `sess-20261208-1450-91c7b2`.

The complete `lemmas/SunPeelingCertificateA639.lean` is verified on Lean 4.33.1, kernel commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Source blob `31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f` has SHA256 `681e6d4466e6f95a64dd4d72385cd639d5ccdef83c27c7461e306244f8440686`.

[Hosted run 48448446477](https://github.com/tharunekam/math-work/actions/runs/48448446477) compiled the entire certificate with warnings as errors in 24.007 seconds, checked all 15 public theorem types and actual axiom sets, and replayed the complete imported/defined environment with `leanchecker --fresh --verbose lemmas.SunPeelingCertificateA639` in 18.838 seconds. Every command exited zero; compiler stdout and stderr were empty. The [full authenticated archive, original receipt and raw logs](../accepted-linux/README.md) are durable in Git. Only the approved standard axioms occur; several closed arithmetic statements use none.

## Exact scope

The unchanged data have 575 prime/order rows, including 41 repeated moduli; 231 peeling steps charge 527 row occurrences and leave 48 core rows. Every repeated occurrence stays in the accounting. The five residual axes have lower bounds 44, 18, 6, 8 and 13. Their product is 494208; the mixed capacity sum is 493473; the difference is 735. The residual period is 2027025. The certificate proves the exact full period, divisibility for every listed modulus, the positive per-step digit slack, and the exact positive restoration-factor bound.

The recursive schedule check is evaluated in 29 blocks of at most eight steps and recombined by the proved `checkSegment_append` theorem. This preserves the original checker, initial data and final target. It avoids the earlier monolithic computation's resource failure. The earlier failed computation and the passing source are distinct results; a resource failure is not a proof of falsehood.

These finite theorems do not establish primality or multiplicative-order semantics of the table, actual arbitrary-residue survivor domains, CRT reconstruction, the arithmetic realization of successive digit choices, or large-prime control. The separately owned modules address those connections. The registered Sun H2 and original conjecture remain open.

## Reproduction and independent arithmetic

The executed exact compiler arguments, source/harness hashes, generated named audit and fresh-kernel commands are in [the original receipt](../accepted-linux/receipt.json). The hosted packet contains all four helper modules in dependency order and their complete binary outputs.

[certificate-arithmetic-audit.json](certificate-arithmetic-audit.json) and its archived JavaScript program independently reconstruct all 575 prime/order rows, 231 steps, 29 chunks, capacities and large integer equalities. This computation is supporting evidence; the Lean compilation and kernel replay above establish the formal certificate.
