# Exact Lean evaluation pilot

Session: `sess-20261210-0059-a615`.

These measurements certify finite subtrees of mask 4459. They do not assert full classification.

| Method | Tree nodes | Compiler wall time | Result |
|---|---:|---:|---|
| Dynamic `rfl` | 255 | 170.951 s | Verified |
| Dynamic `decide +kernel` | 255 | 59.749 s | Verified |
| Literal certificate, `rfl` | 255 | 10.181 s | Verified |
| Literal certificate, default `cbv` | 255 | 6.932 s | Rejected at default step limit |
| Literal certificate, `decide +kernel` | 255 | 5.203 s | Verified |
| Literal certificate, extended `cbv` | 255 | 23.730 s | Verified, research-only option |
| Literal certificate, default `cbv` | 19 | 3.907 s | Verified, different subtree |

The five successful 255-node methods prove the same concrete state and original recorded action tree, or its original deterministic reconstruction. The failed CBV run is preserved as negative evidence; its error-recovery declarations are not accepted proof artifacts. The 19-node trial is a separate subtree.

The literal-certificate kernel method eliminates repeated deterministic choice scans. It is about 32.9 times faster than dynamic `rfl` in this one controlled case. Its object has 281,872 bytes, whereas the extended CBV object's 57,426,256 bytes indicate much larger proof terms. This is a measured local improvement, not a projected full-forest completion time.

Both runs use Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Every successful benchmark reports only `propext`; the generic `Cage70.Checked.combine` helper reports no axioms.

Original workflow commit: `599366729aed7ce66e9f2f351bb083c10487e79e`, run 48447472487, job 148814812110. Follow-up commit: `732d0936a73e449f3b2621e0f6b91b31697e2816`, run 48450845366, job 148826357795. The follow-up does not repeat the two costly dynamic cases.

Complete original ZIP, exact source text, stdout, commands, pins, object hashes and byte verification are preserved in the adjacent JSON receipts. The follow-up's selected kernel object and its helper are also preserved losslessly. The larger generated CBV objects remain identified by SHA256 and by the authenticated original artifact; their exact sources and complete receipts are durable here.

The current standard upstream lint rejects `cbv.maxSteps`, so the extended-step trial is diagnostic only. The kernel winner uses no such option. Compact final source and the remaining search forest are still separate obligations.
