# Independent direct-coordinate replay for the two-spread search

The complete pair-origin census is in AT-MOST-ONE-SPREAD.md. For each of its 95 numerical matrices an independent direct-origin check selected the admissible anchor at position (17 times its zero-based matrix index plus 3), reduced modulo the number of anchors.

All 95 complete output rows agree with the primary computation: anchor identifier, attempted placements, consistent partial coordinate assignments and failed placements. The sampled anchors required exactly 2,308,162 new-layer attempts. None returned a complete design or reached a cutoff. The adjoining JSON array lists matrix, anchor, attempts, consistent partial assignments and failures in that order. For a row with matrix j and anchor a, run `node two-transversals.mjs j a a+1 direct`, substituting the three numerical arguments. The original complete result exhausts all 10,784 anchors.
