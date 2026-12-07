# Actual hosted verification of the two greedy-priority lemmas

The first hosted run compiled both declarations successfully against the pinned canonical statement. This archive preserves the compiler output and the original downloaded artifact; it does not claim a solution of A353709.

- Run: https://github.com/tharunekam/math-work/actions/runs/47260331682
- Job: 144797911513
- Compiled commit: `ded12808a3e348a70f9dd7802f84a9f966a7c4a2`
- Artifact ID: 15805514353
- Candidate: `GreedyPriority.lean`, 12,107 bytes, SHA-256 `de3ff5486e081fd162d0f17846f185ea27bc818d71d34ff3bc02959b6ca94cb4`
- Original artifact ZIP: 17,017 bytes, SHA-256 `f1e79df5f1513202c6aaca1249dbc71f5e6591ced56f62eba5a296a60c2026fc`

`artifact-manifest.json` lists all 20 ZIP members and their exact sizes and hashes. `raw/` holds their byte-for-byte extraction. `job-log.decoded.txt` is the text decoded by the GitHub job-log reader and is labelled accordingly; it is not represented as an original compressed log download.

The actual compiler and isolated runner exit codes are both zero, with no stderr or Lean errors. The three warnings concern unused or unreachable proof tactics. The two audited declarations are:

1. `OMA.A353709PrefixCover.lag_three_missing_bit`: if bit `j` is absent from three consecutive terms, the next term is at most the first term bitwise OR `2^j`.
2. `OMA.A353709PrefixCover.fresh_power_predecessor_partition`: if three consecutive terms are below `2^k` and the following term reaches it, their bitwise OR is exactly `2^k - 1`.

Each actual transitive axiom report contains precisely `propext`, `Classical.choice`, and `Quot.sound`. The independent artifact review verified every archive member, the frozen candidate and generated audit, the package pins, the reported declaration types and axiom locations, and reproduced the hosted receipt byte for byte by running the hash-matched parser against a disposable copy with the receipt removed. This internal review did not rerun Lean and is not an independent community vote.

The registered statement still has its original `sorry` in `main : Function.Bijective a`; neither audited theorem depends on `sorryAx`. The receipt intentionally says `full_root_accepted: false` and `official_tools_check_sh_run: false`. Unconditional surjectivity is the remaining root obligation. No root proof, canonical submission, or publisher-ready marker is part of this research checkpoint.
