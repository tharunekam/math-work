# Four blank sections at dyadic lags through 16,384

Start the two-track backward diagonal dynamics with its first track entirely white and its second track black at site zero. All remaining initial second-track sites are free. At lag 16,384, the first track must contain black in the first 46 sites at one of times 16,384, 32,768 or 49,152. Width 45 is attainable. The extremal 45-bit word is `0x14a31a92c2c7`, with site zero the low bit.

| Lag | Least impossible width | Nonempty prefix words counted |
|---:|---:|---:|
| 1 | 2 | 1 |
| 2 | 4 | 5 |
| 4 | 6 | 13 |
| 8 | 5 | 15 |
| 16 | 9 | 39 |
| 32 | 12 | 93 |
| 64 | 16 | 319 |
| 128 | 20 | 737 |
| 256 | 23 | 2371 |
| 512 | 26 | 5783 |
| 1024 | 30 | 15859 |
| 2048 | 34 | 43265 |
| 4096 | 37 | 119193 |
| 8192 | 42 | 319299 |
| 16384 | 46 | 861057 |

The spatial width includes site zero. Every listed obstruction applies to all anchored starting rows. At positive half-sizes of actual singleton first-wrap agreements, the finite blank test holds only through the genuine sampled horizon. Whenever that horizon contains the indicated sites at all four half-sizes, the four agreements spaced by that lag cannot occur together.

The exhaustive search starts with the fixed temporal pair (all zero, all one) at site zero. From one spatial site's histories write g_t=A_t or B_t. At the next site the first bit at tick t equals the XOR of g_0,…,g_(t−1). This determines its three test bits. If all vanish there are two children. The second bit at tick t is its freely chosen starting bit XOR the cumulative forcing A'_(s+1) or B_s for s<t. All updates use finite Boolean arithmetic and nonnegative arbitrary precision bit masks.

The checker explores the full tree, with one node per initial word and no merging. A second representation interleaves A(t) and B(t) in successive bit positions and reconstructs both children in that encoding. The two enum­erations matched every layer. The witness for each width was separately evolved in spatial coordinates through the whole 3d time interval. An empty next layer proves impossibility irrespective of subsequent bits to the east.

The largest exhaustive run in this table has 861,057 valid nonempty prefixes and 82,290 in its largest layer. The JSON file includes all 15 exact layer lists. Run `node four-return-prefix.js 14` for the full table. The three later times and the use of four total blank sections distinguish this computation from the earlier, much longer single-return obstruction at lag 1,024. This is reproducible finite computational evidence. No unbounded-lag conclusion or Lean certificate for these numerical rows is asserted.
