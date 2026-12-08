# Independent physical replays through 274,877,906,944 updates

The singleton moving-right-front calculation has now completed $2^{38}$ ordinary Rule 30 updates. The first program evolved 160 columns with an eight-tick ternary transfer. A separate four-tick program evolved 100 columns and agreed at every one of the 178 saved times, including 18 early tiled checkpoints. A further four-tick program using 12-bit truth-table tiles checked 112 columns through all 64 adjacent intervals of $2^{32}$ ticks. Every interval ends at precisely the initial state of its successor starting from the singleton, so the 112-cell run also agrees at every one of those 178 times. [160-bit run](https://github.com/tharunekam/math-work/commit/17720aa0d59df10bb05f2d69b43ad4f1df306f6c) · [100-bit run](https://github.com/tharunekam/math-work/commit/5048ded24da01b3c4aabe6e620fa5e987816def3) · [Final 112-bit interval receipts](https://github.com/tharunekam/math-work/commit/df9e20b05b972a9833b73e18bffcde572e366daf)

At half-circumference 257,698,037,764 all three programs found the first failure at $j=47$, bit 95. At half-circumference 202,926,718,980 the 100-bit program established that the first 50 tests pass, and the 112- and 160-bit programs agreed on the first failure at $j=51$, bit 103. The larger finite exclusion horizon uses the independent necessary rank screen. [Actual agreement comparison](POSITIVE-THROUGH-790-BILLION.md)

```
node compare-complete-positive.js positive160-2p38.json cone100-2p38.json positive-checkpoint-tiles.json
node verify112-four-step-chain.js positive160-2p38.json merge positive112-2p38.json
```
