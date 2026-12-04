# Independent review of the eight direct Runge cases

The primary reviewer read `theory/POWER_RATIO_DESCENT.md`, checked its
polynomial approximation, sign, denominator-spacing, and cutoff arguments,
and inspected both implementations. The fixed-sign error comparison is
strict: A*Cplus < B*Cminus and y>x force the nonzero lattice expression
to have absolute value strictly less than 1/T.

The separate `verify_power_ratios.py` was executed again successfully. It
reconstructs the polynomial coefficients by exact Newton interpolation and
uses direct product hashing to verify the entire remaining finite range.
It reproduced exactly the eight stated rows and their two overlapping
solutions. This is a mathematical/computational partial theorem for the
listed ratios, not a Lean proof of the full conjecture. The execution
receipt is saved separately.
