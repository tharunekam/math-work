# Finite certificate through 10^16

The canonical R2 reduction proves with Lean that a prime counterexample has residue 1 modulo 278460 and passes its 25 prime masks. This calculation uses those masks verbatim and tests the sixteenth power-of-ten bound. The previous registered finite theorem ends at 10^15.

The wheel uses the mask moduli 23, 43, 29, 19 and 59. It has 77,280 rows in period 32,151,401 on the parameter k of p=278460k+1. Every k from zero through 35,911,800,617 is covered. Exactly 13,824 candidates pass the 25 original individual masks. The 298 coupled residue identities and the four reciprocal progressions leave 1,236. One is p=1. For 922, the data contains a proper divisor. For the other 313, the data reconstructs exactly three positive denominators and verifies their cross-multiplied identity. No primality decision is needed in this verification.

Run `node finite-cover-1e16.mjs` in this directory. The standalone check recomputes every residue filter, verifies all 298 polynomial identities, asserts exact ordered equality of the exception list, and checks every exceptional witness. The four affine progressions have their analytic proof in the worker's candidate child. The full finite computation currently has an independent integer replay; a Lean kernel certificate for the finite wheel is in preparation. The original unbounded Sierpiński residual remains open.
