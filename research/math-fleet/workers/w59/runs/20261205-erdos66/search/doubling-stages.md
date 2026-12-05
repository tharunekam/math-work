# Finite repairs of a parity-doubled donor

The starting optimization candidate covers positions 0 through 8191. Its ordered counts fail the band on 348 rows. Its SHA256 is `073d237114563970f6504773a654c1ec573d2fa782aaa80bc31bcfdc1fe81f41`. The search sampled even and odd children of verified H4096 parents using NumPy seed 1105057. The retained parent was `bank/rounded-4096-57edits-a3a90f8a95e9.json`. In increasing groups of twelve parent elements, the sampler placed both children of approximately the sum of the doubles probabilities and alternated the remaining children between even and odd. For parent element a, the target per-child probability was min(1, sqrt(log(2a+2)/(2 log(a+2)))). The low 128 positions came from the parent. Subsequent unrestricted weighted repairs could change either parity.

The first prefix search used Python seed 881405. It retained all donor positions above the current trial horizon. Below that horizon it alternated weighted linear repairs with occasional unrestricted quadratic repairs, advancing to the first failing row of the repaired trial. Its H4233 checkpoint contains 342 elements. The second search used Python seed 90412162, starting from that checkpoint. A small pool retained candidate point lists with low total band error. The search selected a frozen prefix, tried weighted Boolean flips in the remaining positions and promoted each improvement after checking every ordered count. Different checkpoints may revise earlier membership bits. Wall-clock limits in the exploratory searches can change intermediate candidates.

The deterministic replay uses the archived H4233 checkpoint and the existing weighted solver. Thirteen successful trials recover the exact archived H4329 and H4363 files and continue to H4373. Their cutoffs and C++ seeds are in `doubling_replay.py`. Each step rechecks all rows from 64 through its horizon minus one using integer arithmetic. Run from the directory containing `search.py` and provide the archived H4233 file at the indicated path.

```sh
g++ -std=c++17 -O3 -DNDEBUG weighted_frontier.cc -o weighted_frontier
python doubling_replay.py intermediate/horizon-4233.json replay-4373.json --binary ./weighted_frontier --seconds 90
```

The weighted C++ source has SHA256 `2e589aab9b4e46d109269466c4c62e1804410539ba3ed9274efb6e447cedf6d1`. The input has SHA256 `f29419b7a2aef2ed368a7bce0478e6533d3b776a8f2325daf89901981b496a14`. The replay returned H4329 SHA256 `855d9352cd15462711df2dcd200e151e1116fa9304e9a79c4d41ec38b3ae5693`, H4363 SHA256 `d6bcdac893ece8799e9dd3ba5b1e0eb462b7e67f67935e29a8f7a388985b861e`, and H4373 SHA256 `d7f92d5d56d0dd64ccfc31a1a5ef1b4c688f417e3a9d66c4b0b852384e24231a`. The final 346-element certificate covers rows 64 through 4372 inclusive. The H8192 target remains open.
