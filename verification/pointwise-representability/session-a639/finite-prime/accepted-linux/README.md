# Verified single-period finite-prime application

Session `sess-20261210-0037-a639`. [Run 48460994178, job 148861030178](https://github.com/tharunekam/math-work/actions/runs/48460994178/job/148861030178) verified [the exact code at fb22d422](https://github.com/tharunekam/math-work/tree/fb22d422ca78792c2e93b13bed06be217242a09b). The proof uses the original 91c7b2 sieve, 87e9's numerical restoration interface, 062e's prime semantics and a639's tables, columns and assembly.

The two public results in [SunFinitePrimeResidualsA639](project/lemmas/SunFinitePrimeResidualsA639.lean) **assume** the exact numerical restoration result for every assignment. Under that premise, they transfer the same witnesses to the prime-order interface and produce a single list of at least 2R or 9R distinct positive residuals. Each residual is 1 mod 4, has 3-adic valuation zero or two, and has no prime divisor congruent to 3 mod 4 in [7, 9239]. The [two independent statements](project/SunFinitePrimeResidualsA639Contract.lean) expand the restoration hypothesis and retain the original numerical endpoint. No proof of that hypothesis or of the registered conjecture is claimed here.

## Verification

Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All 36 commands exited 0. All nine source builds treated warnings as errors. The only compiler messages during source builds were the 18 requested axiom reports in modules four through six. The final audit checked 52 source theorem names and two contract names against their types and axiom reports. All 638 private theorem names were inventoried separately. The [receipt](receipt.json) records every command, exit code, object hash and stream hash.

The final command `leanchecker --fresh --verbose SunFinitePrimeResidualsA639Contract` took 166.862 seconds and returned 0. The [raw output](complete-closure-fresh-kernel.stdout) identifies the contract as the root of a fresh replay including all nine source modules. The source-bound checker is a research check using the official Lean kernel. It does not issue an upstream verdict.

## Recreate and audit the archive

The exact [first part](artifact.zip.part-00) and [second part](artifact.zip.part-01) reconstruct GitHub artifact 16361518523. Join in the recorded order and run the independent checker from this directory.

```sh
cat artifact.zip.part-00 artifact.zip.part-01 > artifact.zip
python3 independent-audit.py artifact.zip --bytes 14484015 --sha256 d22d5f441c8d220c982e050e631549a1ed8b418e44d974b730d52620a19bade1
```

The [audit](independent-audit.json) verified all 103 ZIP members, their checksums and CRCs, all 11 project objects, 72 raw command streams, the dependency graph, all 108 final messages and agreement of the 18 inline reports with the named audit. It also recomputed the 575 prime/order pairs. [Part checksums](archive-parts.json) and [individual member hashes](artifact-member-hashes.json) allow independent comparison. The raw object files are included in the ZIP. The remaining files are also available directly here, including the [job log](job.log).
