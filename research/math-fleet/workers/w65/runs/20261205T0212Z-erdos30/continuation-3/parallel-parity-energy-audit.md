# Independent parity-energy and hosted-search audit

The ordinary proof is in parallel-parity-energy.md, source commit de6fa6de575de150db7ad36db9b3d0b3abf6dd45. The Python verifier was run locally on Python 3.13.5 with command `python /tmp/parity_energy.py > /tmp/parity_energy.json`, exit 0. To reproduce from this directory run `python parallel-parity-energy-verify.py | diff - parallel-parity-energy-output.json`. No Lean toolchain was available in the local environment; the new theorem remains an ordinary proof, not a kernel receipt.

| File | Immutable source commit | SHA-256 |
| --- | --- | --- |
| parallel-parity-energy-verify.py | dc3ff38cba1a83de8732ee1f6bd8e4a3d8d4be98 | 4efcc55921ac11a7e15e7154673db0f8fa4da5969c7f17545c2f0a962d7128eb |
| parallel-parity-energy-output.json | c4e9c52f459ca3c01bed4a78c230c62189fd256c | 499b027aaf1faff1aa44e1b1164915f0380cb4643ae972ab3da03ca5157c4eb3 |

Both files were fetched back through the repository connector and their byte lengths (3655 and 1345) and SHA-256 hashes independently matched the local run. At q=8 all 16,384 colorings up to independent global sign flips were checked, with minimum M=2 (formula lower bound 1). At q=32 and 128 the 64 seeded greedy color searches attained M=85 and 1713, respectively, against proven lower bounds 67 and 1291. The latter are upper bounds on the minimum, not exact minima. These color tests do not repeat the hosted physical chart searches.

## Hosted computation independent archive check

Run 47475953816, exact source 1272afb55a5b1bea26d24b3e6ce27919aa154c9d. All three jobs are complete with success. All nine receipts and ZIP archives are available at immutable W65 worker commit 49320e42c71ef36df42f94a6db968afba598c352. The outgoing owner has already archived them, including independent full trial replay. This audit does not rerun any completed trial. It independently fetched the archived ZIP bytes (concatenating three parts in receipt order for q=32), decoded base64 and recomputed SHA-256, with a standard SHA-256 test vector. Every computed hash matched the receipt and GitHub Actions artifact digest. The receipt's declared trial domain and group histogram total were checked; the domains cover [0,131070) at q=32 and [0,49152) at q=128, without gaps or overlaps. Each of the nine receipt best witnesses was independently checked by reconstructing the trace-one field and checking every chart membership and unordered pair sum including diagonals. Full trial replay is attested by the original independent replay receipts, not rerun by this collaborator.

| q | First trial | Trials | Artifact ID | ZIP bytes | Independently computed SHA-256 | Best |
|---:|---:|---:|---:|---:|---|---:|
|32|0|43690|15914710199|4797624|d0805172d00ddc507b1f5bc007bfb36ff98cb487ba3c13d5416d1fe36a2b5b08|47|
|32|43690|43690|15914557623|4798580|b9a96fb85e2e05adc52a94c547388d3ed15247bd1a0bd395a65d81411225d2b0|47|
|32|87380|43690|15915528514|4798710|e2dcf09fbb58d4447bcf4191a770f4af00b7c4cb8248250d101413ad6c816626|47|
|128|0|8192|15914430928|3163605|950b97f3a49f0179e8e06ddfac1d317eeae980ef5c20efbc6f1731ad071f1db4|147|
|128|8192|8192|15915436388|3163955|090a16bc52a38e5c133c828a4cb359d7d0f2a4b3949beb1f70cab2196558571a|147|
|128|16384|8192|15914974214|3163714|00967099b720901125bce357d361f5cb077f57ca59eb6713529368fe260fbfe4|148|
|128|24576|8192|15913754876|3162005|c21306b8d65cd9083b691afc18487502b988a95f06d76644e81748cc959e7620|147|
|128|32768|8192|15914941161|3163579|d9ea9c24fc0f809562a090efa5b5c7cd5a1accde43e5328d4c80bb285e054e13|147|
|128|40960|8192|15914682112|3166039|3d992b40ae8784c2c60d6aaa9af54a42b85c2ff388373b8743c1445a958c2312|147|

Aggregate histogram q=32: {40:340,41:5620,42:13406,43:44151,44:47030,45:18105,46:2351,47:67}; total 131070. Best witness trial 3272, chart populations [11,7,5,24] (other two segments also attained 47). Aggregate histogram q=128: {136:6,137:1006,138:1658,139:7987,140:15240,141:8414,142:4553,143:4948,144:3703,145:1378,146:243,147:15,148:1}; total 49152. Best trial 23229, chart populations [81,8,10,49]. Full best witness arrays remain in their exact receipt files. All 180222 intended trials have receipts. These are positive finite witnesses for sampled chart arrangements only, not global optimality or evidence of the asymptotic.

The separate collaboration branch does not update the W65 writer's active lease, and can be integrated by the owner at the durable handoff. The root is not complete.
