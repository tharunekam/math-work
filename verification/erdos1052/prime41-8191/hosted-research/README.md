# Repeated-41 pointwise research checks

These checks compile the two source theorems against the original registered reductions and independently replay their Lean objects. Each target has its own verdict, axiom report, command lines, stdout, and stderr. The H1 source removes both exponent hypotheses. The H2 source proves the lower bound on the binary exponent under its stated support and divisibility hypotheses.

| Target | Theorem | Source set |
| --- | --- | --- |
| H1 | `Erdos1052.Force8191Pointwise.forced` | [27 ordered modules](h1-sources.json) |
| H2 | `Erdos1052.Repeated41PointwiseLower.lower` | [22 forest modules, ten arithmetic adapters and two shared H1 dependencies](h2-sources.json) |

The [source archive](research-sources.zip) contains the 59 distinct Lean files. The [environment pins](pins.json) identify canonical commit `74bc0e1825c0f81917213c6adfa07a2db85eb747`, all ten ancestor blobs, Formal Conjectures, Mathlib, Lean 4.33.1, the warm driver, the two manifests, and the archive. The Windows runner verifies these bindings and uses the canonical staging program to rebuild the full registered parent. The two imported ancestor proof implementations therefore come from their registered source files.

Place the [workflow](erdos1052-pointwise-research.yml) at `.github/workflows/erdos1052-pointwise-research.yml` on the research branch. Its support path is `verification/erdos1052/prime41-8191/hosted-research/`, where the job reads `research.py`, `pins.json`, `h1-sources.json`, `h2-sources.json` and `research-sources.zip`. The workflow uses the existing pinned four-case warm driver from the same research checkout. Pushing the workflow or its support package on that branch triggers a run.

Run `python -I research.py inventory` locally to check all source hashes and dependency ordering. If a reviewed source changes in the shared workspace, run `python refresh_inputs.py /path/to/workspace`, inspect the resulting manifest diff and run the inventory again. All 22 forest sources must still agree with the verified H2 forest manifest.

The job writes one check record for each compiler and kernel process. Successfully checked shared modules are reused after matching their object hashes. H2 runs after any ordinary H1 failure. The summary records missing or failed checks and both per-case results. A passing endpoint requires strict compilation, kernel replay and an axiom report containing only names from `propext`, `Classical.choice` and `Quot.sound`.

The eight H2 factorization adapters match the [immutable source checkpoint](https://github.com/tharunekam/math-work/blob/157b05331493e1d403e267e2c9ccdf5d9e528925/verification/erdos1052/prime41-tail/forest-valuation-2333/factorization-receipt.json).

The H2 endpoint now applies the verified natural balance theorem with explicit exponents. Its declaration has the same type. The replay prints any first Lean error directly and verifies the original archives by SHA-256.
