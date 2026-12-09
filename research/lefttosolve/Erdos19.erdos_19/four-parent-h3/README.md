# Four parent families for the registered support-twelve H3

For the original family of blocks on thirteen points, a proper twelve-color completion of a subfamily permits one matching of removed blocks to receive the thirteenth color. The proof in `Candidate.lean` reduces all possible ranks to four kinds of subfamily. A direct numerical replay from the empty geometry checks every physical label in all four banks.

| Subfamily | Representatives | Physical labels checked |
| --- | ---: | ---: |
| General six-line | 4,823 | 285,357 |
| Six triples crossed by a quad | 455 | 27,755 |
| Eight triples | 5,519 | 342,178 |
| Nine triples with no three mutually disjoint | 810 | 48,600 |
| Total | 11,607 | 703,890 |

At ranks six, seven and eight the six-line bank suffices. Rank nine admits an eight-triple parent by the pair-loss bound. At rank eleven, deleting three disjoint triples leaves eight. If there is no matching of three, deleting two disjoint lines instead leaves nine triples without a matching of three. At rank ten, a quad disjoint from one triple can be removed together with it. A quad crossing all nine triples pairs with a six-triple subfamily after deleting three disjoint triples, while the remaining case uses the nine-triple bank. The Lean source treats row permutations, nonsurjective site support and the case where every line is a triple.

Run `node replay.mjs` here to regenerate the four banks, reconstruct the physical colorings and compare the computed hashes, counts and numbers of assignments with `numerical.json`. The `triple-parent` subdirectory preserves the earlier complete reduction through 37,953 representatives. Its 48 affine priorities suffice for every six- and nine-line family. Two of the 5,519 eight-line models require one additional common ordering.

The terminal stress test uses the original 156,962-row ninth-rank JSON produced by the adjacent `terminal-successor-certificates` code. Run `node replay-terminal-splits.mjs path/to/rank-nine.json`, optionally appending a chunk number from 0 through 27. Across 41,400,020 extensions it validates every deletion matching and the shape of the tail. It matches all 85,221 exceptional seven- and nine-line tails and 41,436 sampled eight-line tails to their exact banks. Site compression before canonicalization retains all incidences after deletion.

The stock runs check the original registered proof path against the six prerequisites recorded in each manifest. The four-bank candidate is W18 `c8b66daffaa1602dd1f7a6654d34ac25237e374c`, run `48229478740`. The earlier triple-parent candidate is W18 `98314b6988306b297f605fe5836f0e284d557ed9`, run `48226817468`. The numerical results here are independently reproducible. The native stock verdicts are recorded by those jobs.
