# Reusing completed classes after an improved witness

The positive witness for index 30 is now 58230191320850426443427939. Its complete factorization has 30 distinct prime factors across the two neighbors. The corresponding Lean theorem is committed at db5c87f74ceb73798509c6e9481d8e42118c4ae6 and awaits native verification.

The search retains the original class enumeration at upper bound 117856939876894379285296094. The additional `checkedUpper` argument controls the finite interval actually checked. This preserves original disjoint range indices and allows reuse of the completed classes for prefix sizes 18 through 21 and size 22 indices below 250000. For each new range, the exact selected-prime product and smallest possible missing-prime product first exclude classes whose lower bound exceeds the smaller interval.

The first new range from 250000 through 275000 prunes 21507 parent classes, examines 3493 leaves and 2938 roots, and reports zero potential exceptions and zero unresolved cases. It took 2.593 seconds in the current JavaScript runtime. Full direct-factor-count fixtures independently check every candidate in the four recorded small intervals.

Every receipt records both the enumeration upper bound and the actual checked upper bound. The arithmetic receipts await corresponding Lean kernel verification.
