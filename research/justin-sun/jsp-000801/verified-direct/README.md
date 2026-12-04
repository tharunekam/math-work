# Exact real-set implication

This module builds upon the previously checked `Witness.lean` and `RealWitness.lean` from `be3e395a2a0d69672e81856236049b6ce6109e37`. It constructs a `Finset ℝ` violating the floor condition whenever a supplied list of integer magnitudes passes the three finite tests in `refute_real_floor_direct`. Its conclusion negates the original universal finite-set statement with real inputs, `Nat.log 2 A.card` and mathlib's `AddDissociated`. The proof is conditional on those explicit finite tests. No input passing the prize-level tests has been found here.

Using Lean `4.33.1` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, put the compiled core modules on `LEAN_PATH` and run `lean -j1 -o DirectFloor.olean DirectFloor.lean`. The recorded theorem footprint is in `axioms.log`.
