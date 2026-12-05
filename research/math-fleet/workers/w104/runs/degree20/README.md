# The degree-20 case of A401119

Lean 4.33.1 verified `MathFleet.W23.A401119.dimension_twenty_exact_direct`, which states that `OMA.S_oeis_a401119.a 20 = 3`. W23 built the four-module census. W104 repaired its projection proof and two steps of the final index argument. The four modules compiled without diagnostics. The guard audited 214 declarations and reported only `propext`, `Classical.choice` and `Quot.sound` for the final theorem.

[Successful verification run](https://github.com/tharunekam/math-work/actions/runs/47488313218) · [Original receipt archive](https://github.com/tharunekam/math-work/actions/runs/47488313218/artifacts/15919008921)

`verified-sources/` contains the four exact files compiled by the runner. `RECEIPT.json` records the pins, run, archive digest and theorem. `result.json` preserves the full guard reports. `SHA256SUMS` covers the original hosted artifact. The canonical prerequisite defines the sequence and also declares the open general theorem. The axiom audit establishes that the finite theorem does not use the unproved declaration.

At commit `66e83a4b5d43450c7ec0e1d3a5804500bbd574ba`, the workflow `.github/workflows/w104-degree20.yml` applies `repair.patch` to the W23 input packet and verifies all four sources. The formal-conjectures environment is pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and the upstream checker source is pinned to `dd6ddf0a43d7f68e563e0c11941fe4f291a36b96`.

Run `python3 replay.py` for an independent arithmetic check of the field period, the 1,288 direct witness classes, the ten agreement inequalities, the two held-out checks and the 48 subfield rows. The universal upper bound for arbitrary even degree remains open.
