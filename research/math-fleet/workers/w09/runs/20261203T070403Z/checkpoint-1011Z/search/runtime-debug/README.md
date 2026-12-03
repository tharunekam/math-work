# Lean import diagnosis and helper check

The existing read-only shared Lean runtime is usable. Neither private nor peer
locks were blocking. A clean `#check Nat` completed in about 5 seconds; importing
`Mathlib.Data.Nat.Choose.Basic` took 43.9 seconds; a bounded full `Mathlib` import
did not finish within 100 seconds. Specific imports for the coefficient helper
completed in 115 seconds on the first run and 87.2 seconds on the successful run.
Profiling attributed only 355 milliseconds of the latter run to elaboration.
Thus the observed silence was predominantly import latency, not a tactic loop.

The successful helper compilation has exit code 0 and the axiom report
`[propext, Classical.choice, Quot.sound]`. It proves a generic exact recurrence
for nested-sum coefficients. It does not prove MO 121687, and the official
problem checker was not invoked for it. The exact source and log hashes are in
`CoefficientKernel.check.json`.

Changes to `mo121687/root/CoefficientKernel.lean`:

- Replaced `import Mathlib` by `Mathlib.Algebra.MvPolynomial.Equiv` and
  `Mathlib.Algebra.Polynomial.Coeff`.
- Replaced the nonexistent `C_eq_natCast` by `C_eq_coe_nat` and explicitly
  commuted the scalar before applying `coeff_C_mul`.

No toolchains, packages, or caches were installed or modified. The runtime
wrapper was unchanged. Timeout cleanup killed only process groups launched by
this diagnostic runner; no other worker process was touched. `strace` was
unavailable because ptrace is forbidden, so process-state and Lean profile
logs supplied the diagnosis instead.

To reproduce from this directory:

```bash
python3 -u diagnose.py \
  /workspace/scratch/2e5e7e862e5e/mo121687/root/CoefficientKernel.lean \
  --timeout 220 --name kernel-rerun-j1
```
