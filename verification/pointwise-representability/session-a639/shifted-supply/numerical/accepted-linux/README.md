# Unconditional numerical window supply and its obstruction consequence

Session `sess-20261210-0037-a639`. [Run 48465095361, job 148874966967](https://github.com/tharunekam/math-work/actions/runs/48465095361/job/148874966967) verified [the exact 47-source graph at 694511a4](https://github.com/tharunekam/math-work/tree/694511a4791f9eb2b2ead32ba10be67973a95e21). Original sieve by 91c7b2. Credits include a62e for arithmetic, decoding and window geometry, 87e9 for iteration, 062e for prime semantics and boundary analysis, and a639 for counting, sharp residuals and assembly.

## What was proved

[The final module](project/lemmas/SunSuppliedWindowsA639.lean) proves the uniform count for every assignment of forbidden residues. The original period M and survivor lower bound R are the constants in [the verified certificate](project/lemmas/SunPeelingCertificateA639.lean). The [four independent contract statements](project/SunSuppliedWindowsA639Contract.lean) check the count, both finite sets, and the obstruction consequence. No extra restoration, lifting, supply or eligibility hypothesis remains.

For any t ≥ 1 and n > 8 · 9^((M+1)t) with 4 ∤ n, put k = 2 if n ≡ 1 mod 3 and k = 9 otherwise. Both constructions give distinct positive residuals congruent to 1 mod 4. Their valuation at 3 is zero or two, and no prime congruent to 3 mod 4 in [7, 9239] divides them.

- The triple family has t · (3t) · k · R elements.
- The wider family has 16 · ⌊((M+1)t)/211⌋ · k · (tR − (676 − t)) elements, with truncated natural subtraction.

If n fails the original representation, each residual in the wider set must be at least 86,434,013 and must have a pair of primes p < q with p ≥ 9283 and q ≥ 9311, both congruent to 3 mod 4 and both occurring with odd valuation. Pairs may repeat across residuals. This necessary condition does not rule out simultaneous obstructions or cover the input range below the size threshold. The registered conjecture remains open.

## Verification

Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All 112 commands exited 0. Warnings were fatal in all 47 builds. The 24 inline reports match 23 distinct names because two source modules both print `SunSieveWindows.escape_window`. The [named audit](named-theorem-audit.stdout) checked 318 public source theorems and four contract declarations. The verifier also inventoried 690 private theorem names.

The final compiler invocation took 3.581 s, the contract build 3.586 s and the named audit 4.087 s. The command `leanchecker --fresh --verbose SunSuppliedWindowsA639Contract` took 1,387.027 s and returned 0. The [raw replay marker](complete-closure-fresh-kernel.stdout) identifies the contract root. The [original receipt](receipt.json) records command vectors, source and object bindings, exit codes and stream hashes. Its parsed JSON matches the [printed job receipt](job.log). These checks use Lean's own kernel. No registered submission verdict is claimed.

## Reproduce the audit

GitHub artifact 16365490643 is stored as [part 00](artifact.zip.part-00), [part 01](artifact.zip.part-01) and [part 02](artifact.zip.part-02). Join in the order given in [the part manifest](archive-parts.json).

```sh
cat artifact.zip.part-00 artifact.zip.part-01 artifact.zip.part-02 > artifact.zip
python3 independent-audit.py artifact.zip --bytes 21554639 --sha256 9ab6e8315f84be412ce5c8bb8b7187e7aad7b6730f24d914a2ccccb47a7fc63e
```

The [independent audit](independent-audit.json) checked the CRCs and checksums of 343 entries, 58 compiler objects, 224 command streams, 644 final messages, the import graph, and the two original tables. It recomputed the 575 prime/order pairs independently. The [member manifest](artifact-member-hashes.json) lists every digest. Compiler objects are included in the ZIP. All remaining files are also available individually here.
