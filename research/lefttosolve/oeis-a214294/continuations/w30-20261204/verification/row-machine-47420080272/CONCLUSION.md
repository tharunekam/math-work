# Row-machine predicate repair

GeometryTransfer and BitTransfer compiled cleanly (3.62s and4.12s); RowMachine failed in3.82s. The first error supplied Nat→Bool directly to a Finset predicate expecting Nat→Prop. The retry writes the explicit equality to true; the finite refinement/injectivity errors were downstream of that malformed definition. No closed row-machine check is counted successful from this attempt.
