# A balanced product certificate for finite Sidon sets

Set B=2^w, with B larger than the number of marks. Encode marks x in a finite ruler S with maximum M by the integer P=ΣB^x, and their reflections by Q=ΣB^(M−x). The digit of PQ at M+d counts the ordered pairs with difference d. For a fixed difference the lower endpoint determines the upper endpoint, so each coefficient is at most |S| and there is no carry.

Shift past the diagonal M. Mask the remaining integer with a number having a single low bit in each radix digit. Equality before and after masking implies that every positive-difference count is 0 or 1. The mask needs only logarithmically many shifts. A balanced tree expresses P and Q using offsets relative to each subtree, which avoids storing one full-size integer per absolute mark. The tree for Q is independently checked against the reflected list.

For horizon ten the radix is 2048, the input has 1,025 marks, and the exact maximum is 10,454,206. The GMP implementation checked all 524,800 positive gaps in 7.02 seconds with peak RSS 129,660 KiB in one local run. The negative control 0,1,2 was rejected at gap 1. These measurements are for the native implementation. The pinned workflow separately checks the Lean sources, audits the actual declarations, rebuilds the generated tree from the canonical JSON, and compares the source bytes.

[Finite witness](../../finite/D1-H10.json) · [Generic soundness](W96PackedGaps.lean) · [Low-bit mask](W96PackedMask.lean) · [Tree bridge](W96PackedTree.lean) · [Exact horizon ten theorem](W96PackedH10.lean)
