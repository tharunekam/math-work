# Balanced-half SAT calibration

Run `python prepare.py` to regenerate the exact original 1560-variable, 7055-clause formula. The script checks its SHA-256 against the recorded calibration input. `cardinality-encoder.py` is the exact existing threshold-circuit encoder. `prepare-original.py` preserves the script used for the original run.

Run `python check_encoding.py` for exhaustive small-board regressions of both the threshold assignment and the physical two-half remapping. Every arithmetic progression has positive common difference and four distinct sites within the interval.

The recorded 300-second CaDiCaL run returned UNKNOWN after 15.58 seconds of process time. Its full stdout is in `calibrate.log`. The run produced no refutation. A completed future SAT proof will require independently replayed inferences and an ordinary Lean proof connecting all encoded clauses to the registered mathematical statement.
