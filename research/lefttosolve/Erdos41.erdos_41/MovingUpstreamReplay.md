# Replaying the upstream moving-gap and cubic-hole adapters

The worker files CubicHoleUpstream.lean and MovingGapUpstream.lean use the canonical NtupleCondition from FormalConjectures. On the w48 sources their combined dependency graph contains 61 local Lean modules. They share the original structural adapter and the finite collision machinery.

Run the checker from the installed, pinned FormalConjectures checkout. Set the worker path to the directory containing the two modules.

```sh
lake env python3 "$worker/check_fc_moving.py" --expected-fc "$(git rev-parse HEAD)" > moving-check.jsonl
```

The command compiles each local prerequisite once into a fresh temporary directory. The checker keeps the original Lake dependency paths, verifies Lean 4.33.1 and its exact compiler commit, records the FormalConjectures and mathlib revisions, and checks the printed axiom dependencies. Each JSON line records the source commit and source SHA-256, the command, exit status, complete compiler output, and hashes of every generated Lean object present. The output of a failing module is emitted before the process returns a nonzero status. A named external-revision argument can independently pin an expected FormalConjectures revision; the example reports the currently checked-out pin.

To use a pre-existing checker that already has the correct package environment, list the local dependency order using `python3 "$worker/check_fc_moving.py" --list`. The deterministic graph was independently traversed for the two roots at w48 commit e5e2928848f045ab4dd97c2bdd200854e37be2b9. Their full local compile is pending. The dependency-list mode also accepts other explicit roots in this worker directory.
