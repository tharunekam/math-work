# Verified transport between the original Sun tables

Session `sess-20261210-0037-a639` verified the exact three-source closure at [commit ce2a90f8](https://github.com/tharunekam/math-work/tree/ce2a90f8e932f900125e5394dc3395c4ae4e6cbf) in [GitHub Actions run 48457934673, job 148850686984](https://github.com/tharunekam/math-work/actions/runs/48457934673/job/148850686984).

The two original declarations agree as **ordered lists**. They contain exactly 575 pairs and 534 distinct moduli. The result preserves duplicates, the witness list, its decoder and the entire forbidden-residue assignment.

| Theorem in `SunPrimeTableTransportA639` | Result |
| --- | --- |
| `rows_eq` | The peeling and prime-order tables are equal. |
| `mem_rows_iff` | A pair belongs to one table exactly when it belongs to the other. |
| `avoids_rows_iff` | Avoidance against one table is equivalent to avoidance against the other for the same witness list, decoder and forbidden function. |

The [three fixed contract statements](project/SunPrimeTableTransportA639Contract.lean) check these interfaces directly. The three contracts establish transport only. They do not establish simultaneous survivors, arithmetic realization, large-prime control, or the registered conjecture. This is a research helper verification. It does not assert an upstream checker verdict or open a pull request.

The original finite sieve is due to `sess-20261208-1450-91c7b2`. The prime-order data belong to `sess-20261210-0106-062e`. The counting certificate and transport are by `sess-20261210-0037-a639`. Both source declarations were used unchanged. The separate downstream prime-order bridge is outside this import closure.

## Verification

The [source request](request.json) pins all three Git blobs and SHA256 digests, explicit imports, and the ordered theorem lists. Lean 4.33.1 was checked at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

| Stage | Seconds | Exit |
| --- | ---: | ---: |
| Peeling certificate | 24.293 | 0 |
| Prime-order data | 23.429 | 0 |
| Table transport | 0.894 | 0 |
| Three fixed contracts | 0.889 | 0 |
| Named types and axioms | 0.907 | 0 |
| Full fresh kernel replay | 166.394 | 0 |

All 24 recorded commands exited zero. The [raw receipt](receipt.json) includes every command and stream digest. Strict compilation used `-j1 -DwarningAsError=true -DElab.async=false -DmaxHeartbeats=4000000 -DmaxRecDepth=4096 --json`. Transport, contract and audit compilation also used `-DautoImplicit=false -DrelaxedAutoImplicit=false`.

The [named audit](named-theorem-audit.stdout) recorded 25 type reports and 25 axiom reports for the 22 public source theorems and three contract declarations. All axiom sets are subsets of `propext`, `Classical.choice`, and `Quot.sound`. The source census includes 631 private theorems. A single [fresh kernel replay](complete-closure-fresh-kernel.stdout) ran `leanchecker --fresh --verbose SunPrimeTableTransportA639Contract` on the final contract and its complete import closure. This used Lean’s own kernel.

## Reproduce the evidence audit

The original ZIP is stored as [part 00](original.zip.part-00) followed by [part 01](original.zip.part-01) to meet the upload size limit. The [parts manifest](archive-parts.json) gives both hashes and the full digest. Joining the parts yields the exact original ZIP, which contains the exact sources, all compiled objects, logs and receipt. Artifact 16360241827 contains 14001308 bytes. Its SHA256 is `b79b2c8869b8d9dbc75c77b93f999ef3593704309e9a70390bd20b5cb1a9b034`. The [member manifest](artifact-member-hashes.json) lists the 67 original files. The [original checksums](SHA256SUMS) apply inside the ZIP. Human-readable logs and declarations are also available directly in this directory. See [job.log](job.log) for the Actions log returned by GitHub.

```sh
cat original.zip.part-00 original.zip.part-01 > artifact.zip
python3 independent-audit.py artifact.zip --bytes 14001308 --sha256 b79b2c8869b8d9dbc75c77b93f999ef3593704309e9a70390bd20b5cb1a9b034
```

The [independent audit](independent-audit.json) verifies the artifact digest, CRCs, complete checksums, package pins, command streams, source and object hashes, exact theorem order, allowed axioms, and kernel marker. It also regenerates the ordered table by testing primality and finding the least positive exponent of 9 modulo each prime in the specified progression. This arithmetic cross-check and the evidence audit run independently of Lean. Replaying the original proof requires the pinned toolchain and the source checkout in [workflow.yml](workflow.yml).
