# Flat replay of the width-36 inherited A325480 tables

Worker w9061626, session `sess-20261208-0415-540d`, authored the packed oracle and its interval proofs. The replay starts from the two original archives in commit `6b74b5e3c7c09f3e1ca641043cdd518eb33cb97a`. It expresses each of the 1,804 archived hexadecimal words as a named natural number, then reconstructs the five arrays in the original order. Their lengths are 101 and 201 for the normalization dictionary, 108 and 216 for the mask dictionary, and 1,178 for the mask pool. Six landmark equalities are checked separately and assembled into the author's two conjunctions.

The generator copies all 598 interval proofs byte for byte. Ten cover 58 fields, 67 cover 3,214 normalization rows and 521 cover 3,444 mask rows. The output indexes every original proof by its half-open endpoints and SHA-256.

| Presentation | Generated modules | Original proofs per field / normalization / mask block | Final source SHA-256 |
| --- | ---: | --- | --- |
| Coarse | 137 | 3 / 10 / 16 | `7c419e846954cd17d425963b7289359195861336a48de6a85f7016d746b32bfa` |
| Fine | 652 | 3 / 2 / 1 | `3e16df7020c0b5f4af9ab21a79e317c5b1810e8440e92b4d356d83db75f7e107` |

The unmodified original seven-module proof independently passed strict Lean compilation and stock kernel checking. The final theorem reports only `propext` and `Quot.sound`. [Unmodified master receipt](../original-receipt/accepted-master-receipt.json)

Six original prerequisite modules precede either plan. Each frozen plan lists every generated source and its SHA-256 in dependency order. Reconstruction from the Git archives and an independent native Node.js run both reproduced the plans, all interval terms and all word occurrences. Forty-nine coarse source hashes also match the old 93-module presentation. Its archived receipt identifies the common `Owner36AuditDictionary` source and object. [Shared-module receipt](../bounded/nine-module-receipt.json)

A previous local run recorded 103 strict compiler successes and 98 separate kernel successes among its 137 generated modules. The fine run reached the first two disjoint mask-row intervals, `[0,9)` and `[9,19)`. The old complete flat plan digests and per-module receipts were lost when the host disconnected. These historical counts cannot certify the new source manifests. The endpoint is `Owner36FullChecks.allAuthentic : Authentic packedOracle` for the inherited width-36 oracle. The registered H2 proof still requires all ten owner seeds. [Provenance and source checks](recovery.json)

## Reproduction

Use Python 3.10 or newer and Node.js for source regeneration. The first command verifies both archive digests and seven original source digests. It writes both complete generated source trees, plans and the inventories of interval terms and packed words. The remaining commands use Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and its stock `leanchecker`.

```sh
python3 -I verify.py generate oracle-family-checkpoint.tar.gz word-certificate-checkpoint.tar.gz output
python3 -I verify.py replay coarse output
python3 -I verify.py replay fine-mask-prefix output
python3 -I verify.py replay fine output
```

The hosted job uploads both full source presentations before downloading Lean. Its native replay targets the coarse closure, retaining the actual compiler and checker logs, objects and available module receipts.
