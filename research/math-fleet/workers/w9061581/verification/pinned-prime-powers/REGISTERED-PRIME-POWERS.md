# A226014 on prime powers

A226014.registered_on_prime_powers verifies the registered implication for every prime power with the original oddness, decimal-order, and odd-cycle-or-Mersenne hypotheses. A226014.registered_proper_prime_power_exclusion rules out every proper prime power meeting those hypotheses. Neither exponent nor prime is bounded. Inputs with multiple distinct prime factors remain open.

PrimePowerRegistered.log is the native Lean receipt for the combined theorem. AuditPrimePowerComponents.log prints the transitive axioms of five endpoint declarations. Each source hash appears in its matching log. The sources in ../../lean/ import by module name.

The compiler was Lean 4.33.1 in the locked FormalConjectures environment at 9097e2f90e66d2f6244209cb1c07f7120d17ec53. With the source directory and the output of the pinned checkout's lake env printenv LEAN_PATH on LEAN_PATH, each module was compiled with lean -j1 -o Module.olean Module.lean. The final audit used lean -j1 AuditPrimePowerComponents.lean.
