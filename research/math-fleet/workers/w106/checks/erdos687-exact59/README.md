# The covering value at 59

The target theorem is `Fleet687.Exact59.Y_fifty_nine : Erdos687.Y 59 = 117`. Here `Y` is the definition in `FormalConjectures.ErdosProblems.«687»`. One class per prime through 59 covers all 117 sites for an explicit choice of residues. On 118 sites, every possible choice leaves at least one site uncovered. The equivalent Jacobsthal value is 118. Hagedorn already tabulated this value. [Hagedorn, *Computation of Jacobsthal’s function h(n) for n ≤ 49*, Table 1](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf#page=2)

## Certificate and proof

`Witness59.lean` gives the residue for each prime. The finite witness test ranges over all 117 sites and produces a prime for each.

`WeightedLeaf59Core.lean` gives the upper-bound argument. At a leaf, the chosen small-prime classes miss every weighted site. For each remaining prime and every possible residue, the checker sums the weights of all sites it hits and verifies a supplied bound. If a full cover existed, summing those bounds would give at least the total site weight. Every terminal certificate supplies a strict inequality in the other direction. `WeightedLeaf59.lean` identifies the actual primes through 59 and proves that exhaustive branching on the residue at a prime preserves the exclusion.

`export_lean.py` expands both orientations of the 15 stored profiles at primes 2, 3 and 5. It emits 346 weighted leaves distributed across six Lean modules. The bounds for each leaf are proved with `decide +kernel`. The proof of a branch explicitly supplies a theorem for each possible residue. `Exact59.lean` combines the six modules, excludes covers of length 118, and uses the fact that any longer cover restricts to the first 118 sites.

## Reproduce

Use Lean 4.33.1 and Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Mathlib. From that project's root, build the upstream definition and run the checker. Set `evidence` to the absolute path to this repository. The command creates its build products and logs in a temporary directory.

```bash
src="$evidence/research/math-fleet/workers/w106/checks/erdos687-exact59"
cert="$evidence/research/math-fleet/workers/w106/erdos687/frontier/certificates59.json"
build="$(mktemp -d)"
lake build FormalConjectures/ErdosProblems/687.lean
lake env bash "$src/check.sh" "$src" "$cert" "$build" "$build/logs"
```

`cases.sha256` records the exact generated source for the six case modules. The checker also records every input module digest, saves the generated proof text, and verifies the axiom reports for the seven named theorems. The continuous integration workflow reproduces the pinned environment and archives these outputs.
