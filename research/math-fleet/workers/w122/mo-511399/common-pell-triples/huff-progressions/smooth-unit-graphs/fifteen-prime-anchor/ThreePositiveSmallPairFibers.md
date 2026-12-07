# Three positive fibers from the fifteen-prime search

The small-coefficient-pair search requiring a supported input that uses prime $47$ produced the following three primitive models. The unchanged generalized-Pell solver then determined the complete positive integral input sets on the original three curves.

| Coefficients | Positive inputs | Positive ordinates |
| --- | --- | --- |
| $(2,5,287)$ | $1,24,28$ | $72,6391,8037$ |
| $(3,5,4658)$ | $2,16,310$ | $847,17199,1443981$ |
| $(5,6,5081)$ | $1,24,169$ | $462,46255,858690$ |

The first two enumerations have four admissible square classes each. The third has eight. Each finishes with complete paired Pell bounds. The three complete enumerations were executed twice from separately recovered copies of the production V8 modules, including all square-class rows and exact ordinates.

The complete fixed-fiber receipts are in [three-positive-small-pair-fibers.json](three-positive-small-pair-fibers.json). The Node entrypoint compares exact production results and checks each original cubic product independently. [verify-three-positive-small-pair-fibers.mjs](verify-three-positive-small-pair-fibers.mjs)

The producer used all $17,405$ author-supported heights for the $78$ primitive pairs $A<B\le16$ other than $(1,2)$. It chose the least supported input for which both $1+Ah$ and $1+Bh$ are nonsquares, then sought two further supported inputs, with prime $47$ dividing the product of the first two factors at one or more of the three inputs. All $1,271,141$ considered triples passed through the residue sieve, and all $712$ surviving systems were solved. Their only positive distinct model outputs were the three displayed above.

The surviving-system count includes $704$ nonsplit norm calculations and eight split-norm divisor calculations. All three fixed-fiber results and the positive model lists were independently reproduced. The complete producer finish was observed before a runtime replacement. The full set of $712$ per-system replay receipts and its all-input extension source are being reconstructed from the surviving earlier checkpoint. This archive records the complete three fixed fibers; the standalone producer replay remains pending.
