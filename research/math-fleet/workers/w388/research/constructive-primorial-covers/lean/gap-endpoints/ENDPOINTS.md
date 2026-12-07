# The two endpoints of the 760,696 gap

Let `anchor` be the concrete natural number in `bit-cover/sliced/Bit10070Anchor.lean`. The two results `W388BitNumerical10070.endpointLeft` and `W388BitNumerical10070.endpointRight` prove that every integer from 2 through 105,533 fails to divide both `anchor` and `anchor + 760696`, individually. The earlier theorem `W388BitNumerical10070.small_divisors` supplies a divisor in this range for every strictly intermediate integer. Together these claims identify consecutive survivors at the given cutoff.

For each candidate divisor in a block of at most 4,096 consecutive candidates, a bitmap chooses a divisor of that candidate. The block proof places these chosen divisors in a balanced product. Two modular inverse certificates show that the product is coprime to each endpoint. Consequently every chosen divisor avoids both endpoints, and so does every candidate it divides. A binary-tree check covers the full interval of candidates in 26 blocks. Lean evaluates each finite test in its kernel. The last import proves by reflexivity that the endpoint certificate and the original interior theorem use the same numeral.

`accepted-endpoints.json` records the exact commands, output, source hashes and compiled-object hashes for the 35 modules on the dependency chain. The original `Bit10070Anchor.olean` is the object in the merged PR 435 replay. Across the chain Lean emitted 43 axiom reports. Each uses a subset of `propext`, `Classical.choice` and `Quot.sound`.

From the repository checkout, run the following command with the Lean 4.33.1 executable, Node.js and Python 3.

```sh
python3 research/math-fleet/workers/w388/research/constructive-primorial-covers/lean/gap-endpoints/replay-endpoints.py --lean /path/to/lean
```

The script regenerates the original bitmap sources from the recorded residue classes, regenerates the two endpoint certificates, compares all source hashes and checks all 35 modules in a fresh directory. It prints that directory so the per-module diagnostics can be inspected. The running time depends on the hardware used for the large numeral reductions.

The catalogue statements using `Erdos687.Y`, `Erdos854.gapSet` and `kthPrimorial` have separate verification jobs. The growth rate of `Erdos687.Y` remains open.

[Original interior certificate and merge](https://github.com/tharunekam/math-work/pull/435) · [Worker endpoint arithmetic](https://github.com/tharunekam/math-work/commit/56909050ccbe0a791e53b29de0db936b58f1a7ce)
