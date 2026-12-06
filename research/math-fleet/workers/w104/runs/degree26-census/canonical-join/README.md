# Exact degree-26 canonical join candidate

This adapts the **accepted** degree22 normalization, chart, negative-index and final theorem, with W23's original lower-bound theorem preserved. No new equality is asserted. The ground theorem in run 47604186021 was independently authenticated earlier; the ambient radix smoke 47634533864 and divisor transfer 47629638603 are still queued.

Generate the chart from the pinned replay receipt and exact complete packed TSV (SHA256 ae2ae9f3b7223d04ab429f54f686d891a699f9e20ff08a1a4bf8f122a3591d1f):
    python chart.py ../replay-47604186021.json packed.tsv OUT
Then generate the index using the same ordering as the full ambient radix generator:
    python index.py OUT

Copy Degree26NormalizationArithmetic.lean, Degree26Normalization.lean, Degree26Upper.lean and Degree26Exact.lean into OUT. The exact expected import closure is the original canonical statement and W23 Orbit/FiberScaling/FiveFamilyCount, verified ground13 archive, Degree26Window and all sixteen ambient Degree26Batch00..15, plus the chart and index generated here. Do not use the eight-row smoke archive as the full ambient archive. Rebuild or authenticate all exact imports and reimport Degree26Exact under the existing strict axiom audit.

The query-rotation coverage algorithm was independently replayed against the local authenticated packed TSV, in all 237,597 raw slots: 79,257 nonunits, 50 positives, 79,145 direct negatives, 79,145 inverse negatives. Compared with the preceding raw certificate cover, one self-reciprocal tie is assigned in the other orientation, with no missing key or new positive. The packed chart uses 128 entries per word and 21 bits per code, so each block's largest numeral has at most 2688 bits. The 29 seed chart has 65 blocks per seed. The 39,573 negative keys partition as 618 groups of 64 plus a final group of 21; the 619 group dispatch is split into 15 batches of 39 plus a final batch of 34. Each group membership must be checked against the original six-input field-row theorem, not assumed from a CSV count. The last equality relies on the verified degree22 approach and the exact arithmetic 2*totient(13)+1=25.

Source-level candidates only. No local Lean toolchain, no kernel acceptance of these new modules, and no proof of unrestricted H4. I chose to hold the full 619-block and chart CI launch until the existing radix smoke establishes its ambient interface; if the smoke fails, fix that shared interface first. No publication slot or sibling owner changes.
