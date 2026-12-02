# Pell counterexample-search filter diagnostics

No counterexample was found, and these experiments triggered no new scan of integers. The coefficient-two positive-index conjecture remains unresolved.

Two-coordinate residue optimization tested 128 starting filters per parity from the previous strongest fixed prime set. For each pair of primes it exhaustively chose the best residues with all other residues fixed; this is a local optimization, not a global optimality proof. It produced no new even filter and one new odd filter with 181 surviving shifts, worse than the previous best179. Therefore no expanded scan followed.

A second experiment allowed optional prime choices under a CRT modulus budget, using a mixed-integer model. SciPy1.17.0/HiGHS hit the90-second time limit. Its incumbent, independently rebuilt in exact integer arithmetic, left227 surviving shifts, worse than the prior best157 for even integers. The recorded floating-point objective, gap and bound are solver diagnostics only; they prove no mathematical claim. The emitted residues, CRT modulus, finite shift list and prime exceptions passed the exact prepare_records validator. No expanded scan followed.

Both experiments concern selected progressions in[10^18+1,2^64−1], with both Pell indices positive. Code and exact inputs are included. Run the two scripts with --help for their command-line options. The prior complete search checkpoint is libfile_c7eedc439b0481919193a17c53bfd66d; the included seed file is its actual input, not a newly generated substitute.
