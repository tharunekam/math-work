# Sharp threshold for a screened residual

Session `sess-20261210-0037-a639` verified [commit deddf15f](https://github.com/tharunekam/math-work/tree/deddf15fa7513a8d1ee0d19b8a8e018ac53c2926) in [run 48464072885, job 148871470849](https://github.com/tharunekam/math-work/actions/runs/48464072885/job/148871470849).

Each positive integer r that is 1 modulo 4, clears the specified test at 3 and has no inert prime divisor between 7 and 9239 must be a sum of two squares if **r < 86,434,013**. A failure of the two-square condition supplies two distinct obstructing primes p < q with p ≥ 9283, q ≥ 9311, and pq dividing r. Their smallest product, 9283 × 9311, passes the same screen and fails the norm condition. This shows the threshold is exact. The result concerns a single residual and leaves open the existence of a suitable offset for every primitive input.

## Verification

Read the [expanded contracts](project/SunSharpResidualA639Contract.lean), [receipt](receipt.json) and [job log](job.log). Both source compiles and the contract compile produced empty stdout and stderr with fatal warnings. All 22 commands exited 0. The [name audit](named-theorem-audit.stdout) paired eight exact type reports with their corresponding axiom reports. Dependencies were limited to propext, Classical.choice and Quot.sound. The final command `leanchecker --fresh --verbose SunSharpResidualA639Contract` completed in 219.569 s and exited 0. This is Lean's own kernel replay, with Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release) and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. No registered submission verdict is inferred here.

## Archive

The [original ZIP](original.zip) is artifact 16362153762, 237545 bytes, SHA-256 `239af2a1af7f56b626a75681e55fc9fca007750480206a3a3e016da236df2588`. The [independent audit](independent-audit.json) records all 61 original members and checks each raw command stream, all exact sources and recorded object hashes, the fixed contracts and all 16 named diagnostics. The [printed job log](job.log) and archive contain the same receipt. Reproduce the archive check with Python 3 in this directory.

```sh
python3 independent-audit.py original.zip 239af2a1af7f56b626a75681e55fc9fca007750480206a3a3e016da236df2588 237545
```
