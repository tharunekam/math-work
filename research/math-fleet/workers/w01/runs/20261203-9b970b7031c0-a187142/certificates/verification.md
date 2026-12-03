# Continued-fraction period certificates for oeis-a187142.R1.H1

The 919 positive radicands below 920 comprise 30 squares and 889 nonsquares. For each nonsquare, the table gives a closed period of pairs of natural numbers (m,d). It contains 9294 transitions and reaches a maximum period length of 60 at radicand 919. Python independently reconstructed the count of distinct digits from the emitted Lean literals and matched all 919 entries in the minimum component.

The first diagnostic proof checked the certificate and Boolean soundness lemmas on k≤7 with the full literal data present. Lean 4.33.1 accepted CoreBlock.lean using check-lean -j1, exit 0, with zero diagnostics. Elapsed time was 189.646 seconds, with 21.369 user seconds and 49.505 system seconds. This run did not collect peak RSS.

The full corpus comprises 115 blocks of 8 indices with kernel reduction. It includes index 0 solely to simplify block coverage. The statement valid_of_le is used only for nonsquares. The heaviest block (block 107) contains 173 transitions. Range coverage follows from Nat.div_add_mod and the explicit bound 919.

The file full-check.json is written by the runner on completion and records the actual compiler exit code, elapsed time, and peak RSS. A full target acceptance additionally requires combining period validity with the real-valued stream bridge, cardinalities, and independent minima proof under the official checker.

The full period-certificate source passed Lean 4.33.1 at 2026-12-03 07:59 UTC. The compiler exited 0 with no diagnostics after 154.534 seconds, using 3,889,156 KiB peak RSS. The source SHA-256 is d3cbd527658c85c626928973e7aece645d6d8efe246edbcfcc56f12e2422dfde. The independent equality with the minimum table is a separate component.

The count-table equality also passed Lean 4.33.1 on 2026-12-03 at 08:07 UTC. The source LookupCheck.lean combines the exact production CF count definition, the finalized packed minimum-table definition, and the complete Lookup.lean snippet without the unrelated declarations. The result proves that all 919 positive radicands have the stated numerical distinct-digit counts, conditional on the separate real-CF-to-period-cardinality bridge. The run exited 0 with no diagnostics after 332.845 seconds and used 3,177,580 KiB peak RSS. Its SHA-256 is 52dab12760a40c9b47baa89c8778a1800606023445eb0890147ee59f514faad3. The snippet included in the assembled proof has SHA-256 569699a51bd407499678abef8d05b8a394220b6916719448947fce2dd4269207. See lookup-check.json.
