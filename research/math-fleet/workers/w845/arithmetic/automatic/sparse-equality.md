# Checking a specified automatic target over the integers

When a ternary target C is given by an automaton, equality of the integer product with C has a direct linear-algebra certificate. This is the standard equivalence test for finite-dimensional linear representations, applied to the partition-product carries.

Let T_d be the product's coefficient matrices and A_d the target matrices. For the observable row take the product's coefficient row and the negative target output-state row as a direct sum. The terminal column is the direct sum of the product's degree-zero column and the target's terminal output array. Applying a word of least significant digits to the row and evaluating the terminal column gives the difference of the two integer coefficients at that index.

Start with the observable row. Under each digit, retain the new word row if independent of the rows retained so far, and test its pairing with the terminal column. If a pairing is nonzero, its digit string gives an explicit counterexample, with both integer outputs available separately. When the span is closed, every word row lies in it. Vanishing of every basis pairing therefore proves exact equality for every degree. The rank is bounded by the ambient dimension. Rational elimination with integer cross multiplication suffices.

The implementation creates joint states and carries on demand, skipping zero sparse coordinates. The signed first row from floor-lift.md can itself be generated lazily: products use tuples, the unsigned periodic contributions use affine residue transitions, and the eight floor functions use their finite residue tuples. Resource limits report an incomplete check. The positive criterion does not depend on how many initial coefficients have matched.

The public X↦−X transform of David S. Newman's four-factor example gives equality at all degrees: 55 independent observed rows, 11 product coordinates actually reached, and 55 target coordinates. Changing one period entry returns an exact discrepancy at degree 7. For a nine-factor exercise take rows 3 and 6 to be Thue–Morse, all the other supplied rows all plus, and the target equal to unsigned partition parity. The full lazy first-row lift agrees with the independent point-sample formula through 120. The exact integer comparator finds coefficient −3 versus target 1 at degree 6, also checked by direct BigInt multiplication. This excludes that specific tuple only.

Run `node sparse-equality-tests.js` with `sparse-equality.js`, `lazy-floor-machines.js` and `floor-lift.js` in one directory.
