# Verified shifted supply with exact finite-set counts

Session `sess-20261210-0037-a639`. [Run 48463528380, job 148869646188](https://github.com/tharunekam/math-work/actions/runs/48463528380/job/148869646188) checked [the exact code at 39f64345](https://github.com/tharunekam/math-work/tree/39f6434572deb57509911d03a91f78ce00873436). The proof uses the original 91c7b2 sieve, 062e's shifted prime-order semantics, a62e's repeated and enlarged windows, and a639's columns and finite sets.

[The three source proofs](project/lemmas/SunShiftedSupplyA639.lean) assume the uniform `Counted M R` condition. Each shift and column can use its own forbidden family. For the two geometric windows, the proof maps the finite index type through an embedding and counts its image exactly. Write k = 2 if n ≡ 1 modulo 3 and k = 9 otherwise. Under the stated size and parity hypotheses, the triple construction gives t · (3t) · k · R distinct residuals for M ≥ 39. The enlarged construction gives 16 · ⌊((M+1)t)/211⌋ · k · (tR − (676 − t)) for M at most the published cap, using truncated natural subtraction. Both retain the witnesses and the prime cutoff at 9239.

The [fixed contracts](project/SunShiftedSupplyA639Contract.lean) record the exact output and hypotheses. This verification leaves the supply of `Counted M R` to the separate one-period proof. It gives no registered verdict on the Sun conjecture.

## Verification

Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All 46 commands exited 0. The 14 source builds treated warnings as errors. The 24 requested inline reports correspond to 23 distinct theorem names because two modules both print `SunSieveWindows.escape_window`. The [named audit](named-theorem-audit.stdout) checked 58 public source names and three contract names. The verifier inventoried 629 private theorem names separately.

The final `leanchecker --fresh --verbose SunShiftedSupplyA639Contract` took 198.713 seconds and returned 0. The [raw marker](complete-closure-fresh-kernel.stdout) identifies the contract as the root of the fresh replay including all 14 source modules. The [original receipt](receipt.json) includes all commands and their exit codes, hashes and raw stream paths. The parsed receipt is identical to the one printed in the [job log](job.log).

## Reproduce the archive audit

The [original ZIP](artifact.zip) is GitHub artifact 16361653690. Its 133 files include all 16 project objects. All non-object members are also present as individual files. Run the independent Python check from this directory.

```sh
python3 independent-audit.py artifact.zip --bytes 10878992 --sha256 261ffc0a42df99d3cfa126ffb3081b6d45e3b8b149a77797d7952c00b55ac274
```

The [independent audit](independent-audit.json) verified ZIP member CRCs and checksums, 92 command streams, the 14-source dependency graph, all 122 final type and axiom messages, the 24 inline reports and the relevant source/object hashes. It recomputed the 575 prime/order pairs directly. The [member manifest](artifact-member-hashes.json) lists each file's digest and size.
