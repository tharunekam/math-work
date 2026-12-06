# Every single-coefficient replacement preserving three of five positive inputs

On the eleven published five-input triples, choose any two coefficients to retain and any three of the five positive input heights. Across all 330 choices, varying the remaining coefficient over all positive integers yields exactly two other unordered triples of distinct coefficients.

| Source | New coefficients | Three retained inputs |
|---|---|---|
| (1,24,97) | (1,97,17480760) | 1,5,26 |
| Dujella's (1,8,28440881) | (1,28440881,50555242668840) | 1,609960,20720703 |

The first of these has exactly the stated three positive inputs at all heights, with roots 58534, 504846 and 5564259. The established `genericCover([1,97,17480760])` resolves all four square classes; the full receipt is `dual-17480760.json`. For the second triple all inputs through 100,000,000 were searched. The retained marks have exact roots 53625286782, 18063712477683367561 and 3576525793640760103264. Twenty-one modular sieve survivors were checked by exact integer square root, leaving these three inputs in that interval.

[The square-class reduction](ThreeHeightCoefficientRigidity.md) makes the replacement condition three equations \(1+h_i c=d_i y_i^2\). Every retained class is subjected to the exact split, paired, or modular single-orbit proof, with the true pair fields \(\operatorname{sf}(h_i h_j d_i d_j)\). At the six choices giving an original factor above the safe integer range, the other two coefficients give the same square class by the prescribed input; its division into the original BigInt factor is verified square exactly. The 330 outcomes comprise 9 split, 271 paired and 50 single-orbit calculations. Tautological replacements and values repeating a fixed coefficient are removed only after checking the full positive solution list. This covers one varying coefficient at a time, without a bound on its size. The catalog groups the original examples attributed on [MathOverflow](https://mathoverflow.net/questions/511399).

Run `node verify-three-of-five.mjs` to replay the 330 unrestricted exclusions. The known 3-of-5 coefficient replacement to 17480760 is also the marked abscissa on the dual published example (1,5,26).
