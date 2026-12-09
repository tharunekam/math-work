# Equal LCMs of six consecutive integers

For distinct six-term blocks the **only** equal-LCM pairs are 4–9 with 5–10, 6–11 with 7–12, and 14–19 with 16–21. Each pair overlaps. The [proof](THEOREM.md) covers all positive starting points without a height condition.

The [Lean reduction](lean/SixDefectReduction.lean) proves that every possible collision gives exactly one of four sixth-degree product equations. A clean rebuild reproduced the compiled hashes of all four local Lean modules. The [arithmetic argument](proofs/ARITHMETIC_INPUTS.md), [certified real elliptic integrals](proofs/REAL_ELLIPTIC_LOGS.md) and [height and lattice calculation](proofs/ALL_FOUR.md) reduce each equation to a rigorously bounded range. Two different integer enumerations reproduce the complete list; the [independent review](proofs/INDEPENDENT_REVIEW.md) also checks the exceptional points and differential.

Run `python3 verify.py` with Python 3.12 or later. The standard-library replay checks the archive digest, eight exact integer lattice certificates, the two final enumerations, and the LCM of every surviving pair. Its [expected output](verification.txt) is included. Full replay of the symbolic and numerical inputs additionally uses SymPy, python-flint 0.9.0 / FLINT 3.6.0, and the documented Magma computations. The [immutable worker checkpoint](https://github.com/tharunekam/math-work/tree/dc080f8a8ce6916fd473d8c0d04c9170819e2889/research/math-fleet/workers/w12/jsp-000550) contains the checker receipts.

With the [five-term result](../length-five/) this closes two fixed lengths of Erdős 677. The original arbitrarily long interval question remains open. This research result has Lean-verified components; it is not an end-to-end Lean proof or organizer acceptance.
