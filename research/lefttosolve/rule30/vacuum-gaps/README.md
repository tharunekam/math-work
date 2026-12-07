# Rule 30 vacuum gaps and finite pulses

For natural numbers t, g, w satisfying g+w=2t, **a nonzero configuration with a white gap of length at least g can die by time t exactly when some configuration with a leftmost black cell evolves into a finite pulse of width at most w at time t**. The theorem is `Rule30VacuumGap.gap_iff_pulse` in [GapPulse.lean](GapPulse.lean). The definitions there fix the lattice orientation and the convention that the white gap is immediately followed by black.

One direction cuts the initial configuration at that black site and uses finite propagation. The converse extends a periodic right output ray backwards through Rule 30. The four possible boundary pairs give a periodic predecessor ray at each step, preserving the required left endpoint. [PeriodicRay.lean](PeriodicRay.lean) and [RayExtension.lean](RayExtension.lean) implement this reconstruction. [MonotoneGap.lean](MonotoneGap.lean) converts a verified finite depth into a bound at every greater depth. [FinitePulse.lean](FinitePulse.lean) and [VacuumGap.lean](VacuumGap.lean) also prove a logarithmic improvement on the extinction light-cone bound for arbitrary gaps; their dependencies establish the moving-prefix clocks and marker estimates.

All 27 exact source modules and 81 explicitly audited declarations passed warning-strict Lean 4.33.1. The main equivalence uses propext and Quot.sound. The existing singleton PackedOrbit source is reused unchanged from the neighboring period-16 research directory. [Pinned checker run](https://github.com/tharunekam/math-work/actions/runs/47706336749) · [machine-readable receipt](kernel-receipt.json) · [axiom output](axioms.log).

With the pinned Lean compiler on the path, run `python3 research/lefttosolve/rule30/vacuum-gaps/verify.py` from the repository. The script verifies the original Git blobs and compares every audited declaration and axiom list in a fresh object directory.

The stationary center-column density for the single-black-cell initial condition remains open.
