# Further complete intervals on 45 coefficient pairs

The program arbitrary-projection.mjs searches every c>b through 10^12 that has at least two positive inputs x≤8192 for its specified a,b. It then finds every positive input through 10^120 on each selected curve. The 45 pairs here supplement the separately recorded pair (1,2).

| Quantity | Total |
|---|---:|
| Initial incidences | 258,238,648 |
| Selected curves | 25,900 |
| Square classes considered | 11,637,608 |
| Candidate integer abscissas visited | 5,844,833 |
| Curves with two marks | 17,929 |
| Curves with three marks | 7,889 |
| Curves with four marks | 72 |
| Curves with five marks | 10 |

The receipt includes each pair's exact parameters, counts, every four- or five-mark result and the Git blob identifier of its standalone result. The 45 pairs and (1,2) have disjoint coefficient triples. Across all 46 pairs the bounded counts are 18,582 two, 8,772 three, 82 four and 11 five. Each of the eleven five-input rows matches a previously published model. Every bound in the selection and input projection matters.

Run the existing standalone source once per entry using `node arbitrary-projection.mjs a b 8192 1000000000000 120` from this directory. The pair-selection and continued-fraction completeness proofs are in ArbitraryInputIntervals.md.
