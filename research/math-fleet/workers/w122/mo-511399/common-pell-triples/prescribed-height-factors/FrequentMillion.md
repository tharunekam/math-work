# Complete positive inputs on every million-coefficient model with three frequent marks

Take the 31 prescribed heights in the original coefficient census. In the complete range \(0<a<b<c\le1{,}000{,}000\), any triple with three or more of them has at most five positive square-producing inputs in total, with no bound on those inputs. The only five-input triples are the published \((1,2,53),(1,5,26),(1,11,316075),(1,24,97),(1,55,276)\).

| Complete number of positive inputs | Raw triples | Distinct primitive triples |
|---:|---:|---:|
| 3 | 65 | 59 |
| 4 | 28 | 28 |
| 5 | 5 | 5 |

The prescribed heights in the source's order are \(1,3,2,8,4,7,5,24,15,6,120,13,11,10,9,21,20,17,35,41,29,14,73,39,48,33,34,12,161,40,168\). The exact difference-divisor sieve from [PrescribedCoefficientBoxes.md](PrescribedCoefficientBoxes.md) runs on every largest coefficient through one million and all triples of height rows. Its final checks examine 1,312,842 coefficient pairs, and every accepted input is evaluated in the original cubic. The result recovers all 94 raw triples of the [earlier fixed-first-coefficient computations](../../common-mark-search/README.md). Four further raw cases are \((93,384,107613),(160,481,616321),(23,1057,637562),(8,11,820091)\). The original normalization and the recently proved varying-pencil relationships remain applicable.

For each of the 92 distinct primitive triples, the standard six-module `genericCover` entrypoint resolved all positive inputs. Its 617 individual square-class rows and complete lists of ordinates are recorded in `frequent-complete.json`. For a raw triple with gcd \(g\), keep those primitive inputs divisible by \(g\) and divide by \(g\). This accounts for all 98 raw triples at their original scale. Among the prescribed heights alone, 97 triples have three and one has four. The table gives the stronger all-height distribution.

Run `node verify-frequent-million.mjs summary`, `node verify-frequent-million.mjs box` and `node verify-frequent-million.mjs fibers` to check the source comparison, complete coefficient enumeration and independent all-height entrypoints.
