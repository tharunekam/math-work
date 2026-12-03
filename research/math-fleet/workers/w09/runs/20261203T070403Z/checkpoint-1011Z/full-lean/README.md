# Ordered averaging for MO 121687

All Lean declarations in this directory use rational multivariate polynomials. `Below p q` compares the rational coefficient of every exponent vector. The proofs allow any type of independent variables and any coefficientwise ordered chain of inputs. The code under this directory is an auxiliary formalization for the exact original statement in the OMA checkout.

## Checked dependency chain

- `TopKernel.lean` defines coefficientwise positivity, proves closure under products and substitution, and expands the full averaged-minus-original polynomial into its exact binomial degree gains.
- `Elementary.lean` proves that its list-based elementary symmetric polynomial equals the indexed powerset-cardinality sum, including repeated input values. The normalized one-deletion inequality handles coefficientwise ordered polynomial inputs.
- `TopLayers.lean` identifies the two independently selected layers with the four possible predecessor-membership flags. `Exterior.lean` proves the exterior factor is a nonnegative, increasing coefficient test on the realizable grid.
- `ComponentMerge.lean` joins the exact conditional top gain, the increasing exterior coefficient test, and the finite upper-set theorem. Its final `component_merge` needs precisely `ComponentCertificate` for the requested cardinalities.
- `GlobalIteration.lean` proves that repeated merging reaches the diagonal while preserving the original sum. `PartialIteration.lean` proves that stopping with two lower terms suffices if their three-variable endpoint has an independent bound.
- `ThreeShape.lean` identifies the three-level elementary polynomial with the four exact indicator terms, including the lower-degree boundaries.
- `RoundedMixture.lean` identifies the folded list expression `mixture` with the indexed rounded right-hand polynomial in R1.H2, retaining multiplicity two for the empty term. It assembles the component merge into a merge theorem for the entire mixture and discharges every baseline-one profile using the independently checked `TopQOne` theorem.

## Verification

The adjacent `*.check.json` records state the compiler command, exit code, source and log hashes, elapsed time and pinned runtime. Each adjacent `*.log` contains Lean's axiom report. The final wrapper invocation for a source is `python3 mo121687/full-lean/check.py NAME.lean` from the workspace root. The optional `--dev` uses the isolated read-only dependency runner. All imported local theorem modules need their corresponding checked oleans on the configured paths.

Contraction sources are in `../contraction-lean`, and finite order sources are in `../uniform`. The public reduction used as the mathematical interface is the separately attributed `intake/mo-121687.R1.lean`. Status of the whole root conjecture is tracked separately by the root task.
