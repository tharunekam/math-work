# Finite lower bounds for Erdős problem 711

At the left endpoint `2318826704869794797162959639444343397473628`, twenty distinct moduli from 1 through 400 have just nineteen possible representatives in the open interval of length 1488. Every successful tuple for that endpoint therefore needs open length at least 1489. This is a finite lower bound for the original problem.

`HallCertificate.lean` proves the finite pigeonhole obstruction in the same open-interval formulation as Formal Conjectures. `ProgressionCertificate.lean` checks a row by bounding the consecutive multiples between the two endpoints. `Hall400.lean` instantiates both lemmas. The source generator checks independent integer enumeration before emitting Lean. The kernel checks the resulting arithmetic, injectivity argument and interval endpoints.

`WindowResidues.lean` also proves six finite results about deleting a row, its allowable offsets, and varying its residue while fixing those of the retained rows. Its final coverage equivalence assumes realization of all residues in the class.

Both scripts take the path to Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). All Lean files in this packet use the standard toolchain alone.

```sh
python3 verify_hall_case.py /path/to/lean three-layer-400.json reproduced-hall400.json
python3 verify_core.py /path/to/lean
```

The archived receipts record command lines, exit codes, source digests, and kernel axiom reports. `verify_core.py` regenerates `verified-core.json`.
