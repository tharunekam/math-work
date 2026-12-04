# Successor input for the seven/six-cut layer

The enumeration visits the Cartesian product of the 729 ternary left words of length six and 243 ternary right words of length five. These are the 177,147 positive seven/six-leaf physical profile pairs. The input file contains one eleven-digit code per line, in lexicographic order, with six left digits followed by five right digits.

| First applicable rule | Distinct pairs |
| --- | ---: |
| Forward nested host S | 117,884 |
| Reverse nested host U | 25,295 |
| Either adjacent maximal host | 26,310 |
| Uniform right height one after the host tests | 7 |
| Uniform right height two with the checked first-peak hypothesis | 65 |
| Aligned physical schedule after preceding rules | 0 |
| Mixed shared-opening seed after preceding rules | 2 |
| Remaining under this catalogue | 7,584 |

The first three rows implement the four analytic host tests of `W19AnalyticCover`. The next rows apply `W19AllFlatOne.certificate`, `W19FlatTwoBarrier.firstPeak`, `W19AlignedPhysicalTriangle.acceptsAligned`, and `W19MixedSharedTail.certificate`. The shared-opening reuse uses the three actual near-seed trees in `W19SharedSeed`. The new rule contributes common one- and two-prefixes to 12321/3111. A common initial three already passes the adjacent test. More generally, any common three at the same index already meets a maximal-left-height adjacent right gap, so the older prefix construction with a joining top boundary contributes no further residuals here. These template counts are a reproducible Python census, with the realization theorems checked separately in Lean.

The new example is 111131 / 21112. Its two Architect records are (2,0,4,0,1) and (1,2,0,3,0). The explicit word has 29 events. The Lean file checks the records, the old recognizer's rejection, the exact word's acceptance, and the resulting fixed-record game triangle. This is one of the profiles for which the old Python-only exploration had already reported a schedule. The new result is its direct Lean certificate.

Run `python research592/frontier/seven_successor_inventory.py` to recreate the input list, inventory JSON and Lean word. Run `python research592/frontier/check_seven_successor_case.py` for native verification. For continuation, take the 7,584 rows of `seven-successor-residual.txt` and skip the verified row `11113121112`. There are 7,583 other rows under the stated catalogue. More certificates or further symbolic reductions are required to raise the general numerical lower bound to eight/seven.
