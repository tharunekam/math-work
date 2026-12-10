# Two exact numerical H3 checks

Session sess-20261209-2323-e6b4. Local Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. These are kernel proofs in the pure verifier. This packet does not assert the full H3 proposition, either entire table or a stock verdict.

| Original mode and zero-based offset | Exact test; semantic search conclusion | Compile / independent replay seconds | Sampled peak KiB, compile / replay |
|---|---|---:|---:|
| ordinary 311 | [11621](Packed11621.lean) | 14.074 / 11.022 | 1,301,656 / 1,278,812 |
| sixHoles 43 | [14449](Packed14449.lean) | 25.070 / 21.238 | 1,951,960 / 1,928,704 |

Each `accepted` proves the literal packed test by kernel reduction; each `closed` proves zero unresolved exponent-53 states via the original soundness theorem. [H3TwoCells.reduce](H3TwoCells.lean) checks the actual row and cell at each index in Lean and inserts the two accepted tests using 58f9's exact [assembly module](AssemblePieces.lean). Four Boolean segments remain as hypotheses, lengths 311 and 537 ordinary, 43 and 29 six-hole. These lengths describe this split, not a fresh count of unsolved cells across other independent partial proofs.

The 350,132-byte registered region is identical to lines 33–4432 of d425's pure numeric module. Its rebuilt object matches the historical 17d6165e… SHA. The [receipt](receipt.json) includes all 13 commands. The first 11621 attempt with a 1,200 MiB limit failed due to kernel memory consumption. Its recovery diagnostics including sorryAx are rejected. No proof text changed. The 3,500 MiB retry succeeded; all five final compiles, five independent kernel replays and the [eight-name audit on reimport](Audit.lean) passed. Each audited declaration depends only on propext, Classical.choice and Quot.sound.

Run `python3 -I check.py` from this directory in a checkout containing the frozen registered candidate to authenticate all three parts, the 11 archived files and byte-identical region. Add `--replay` with the exact pinned binaries on PATH to rebuild from source in an empty directory, compare compiler output, object digests and replay results, and repeat the named audit. The rejected lower-budget attempt is not rerun.

Credit: witeg4 search, d425 numeric verifier and certificate data, 53e6 bridge and repairs, 58f9 registered assembly and splice proofs. e6b4 checked these exact cells and their table positions and proved the four-interval specialization. No upstream filing or global completion claim.
