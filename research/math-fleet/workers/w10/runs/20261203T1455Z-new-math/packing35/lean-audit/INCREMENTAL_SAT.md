# Isolated incremental SAT capability

The official PyPI `python-sat` wheel was installed successfully into
`/tmp/w10-180210011b6a-packing/python-sat`, with no global package or peer
runtime changes. Installed versions are **python-sat 1.9.dev25** and
**six 1.17.0**, running under Python 3.12.16. The installer used wheels only,
the official `https://pypi.org/simple` index, a 15-second network timeout, and
one retry. `verification/python-sat-install-report.json` records the exact
download URLs and wheel SHA-256 values. The `/tmp` package target is temporary;
the source helpers and receipts are preserved here for the research branch.

## Verified controls

Tiny control formulas passed for these installed wrappers:

| Solver name | Wrapper's documented solver version |
| --- | --- |
| `cadical300` | CaDiCaL 3.0.0 |
| `cadical195` | CaDiCaL 1.9.5 |
| `glucose4` | Glucose 4.1 |
| `minisat22` | MiniSat 2.2 |

These compiled bindings differ from the research CLI's CaDiCaL 2.1.2.
`verification/python-sat-controls.json` records the native extension's exact
path and SHA-256, source hashes, returned models, assumption cores, and
blocking clauses. Controls established SAT/UNSAT, model validity, temporary
assumptions, persistent added clauses, conflict-limited solving, enumeration
of two projected assignments despite nuisance variables, and guarded blocks
that preserve a different assumption case. No packing instance was loaded.

## Research use

Official API documentation:
<https://pysathq.github.io/docs/html/api/solvers.html>.

```python
import sys
sys.path.insert(0, "/tmp/w10-180210011b6a-packing/python-sat")
sys.path.insert(0, "/workspace/scratch/180210011b6a/packing35/lean-audit")
from pysat.solvers import Solver
from incremental_sat import (
    normalize_literals, model_satisfies, project_model, block_projection,
)

# clauses, boundary_variables, and case_literals come from the exact model.
assumptions = normalize_literals(case_literals)
with Solver(name="cadical300", bootstrap_with=clauses) as solver:
    for _ in range(max_profiles):
        solver.conf_budget(conflicts_per_call)
        status = solver.solve_limited(assumptions=assumptions)
        if status is None:
            # Incomplete search; no UNSAT or exhaustion conclusion.
            break
        if status is False:
            # This assumption case has no remaining unblocked profiles.
            break
        model = solver.get_model()
        assert model_satisfies(model, clauses, assumptions)
        profile = project_model(model, boundary_variables)
        # Save profile, model, instance identity, and search history here.
        block_projection(solver, model, boundary_variables, assumptions)
```

`block_projection` negates only the specified profile, rather than all
internal or placement-variable assignments. Passing the active assumptions
adds their negations to the clause, so that the block applies only when all
those assumptions hold. Omitting assumptions makes the block global.
Variables must be distinct positive IDs actually present in the returned
model; missing values are rejected rather than silently treated as false.

Budget exhaustion or stopping at `max_profiles` is partial enumeration.
Even computationally exhausted enumeration still needs the mathematical
coverage argument and independently checkable certificates before it can
serve as a Lean proof. These helpers neither generate nor check such a proof.

The tiny controls can be reproduced with:

```sh
python3 -B /workspace/scratch/180210011b6a/packing35/lean-audit/verify_incremental_sat.py
```
