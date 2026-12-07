# All subsets with local orders at most 250

The completed alternate traversal covers all 2,251,799,813,685,248 subsets of the 51 eligible odd primes. Its unique nonempty base-three Fermat modulus is

    4575029719019716657888237574346351223346.

Its predecessor lies strictly between the fourth powers of 8,224,291,214 and 8,224,291,215. Thus the bounded-local-order classification has no fourth-power witness. The original problem remains open for larger local orders and for the other parameter classes.

The source checks the complete subset partition and tests every surviving mask against all of its selected orders. The Python driver independently checks the full Fermat congruence and the integer fourth-root bracket. `replay-250.json` contains the complete driver output. `replay-250-receipt.json` binds it to the source and compiled binary. A fresh compilation with maximum remaining depth 42 reproduced the exact binary hash. The independent traversal with maximum remaining depth 38 continues.
