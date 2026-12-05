# The covering value at 59

For the seventeen primes through 59, a choice of one residue class per prime covers the first `h` positive integers exactly when `h ≤ 117`. The corresponding Formal Conjectures theorem is `Fleet687.Exact59.Y_fifty_nine : Erdos687.Y 59 = 117`. Hagedorn tabulated the equivalent Jacobsthal value 118. [Hagedorn, Table 1](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf#page=2)

## The certificate

`IntegerWitness59.lean` checks an explicit assignment against every site from 1 through 117. It checks directly from the divisor definition of primality that the list contains exactly the primes through 59.

For the upper bound, `WeightedLeaf59Core.lean` proves that a full cover must assign every weighted site to a prime. Each fixed residue misses every site in the list. For each remaining prime, the largest total weight of any of its residue classes bounds its contribution. Every leaf has more total weight than the sum of these individual bounds. A binary histogram accumulates the weights by residue. Its soundness theorem connects the computed bounds to the original sum over sites.

`export_lean.py` reads the 15 profiles for parity zero, computes bounds directly from the stored site weights and emits all 173 terminal proofs. Small modules limit the peak memory of a Lean process. Every terminal comparison uses `decide +kernel`. The generated `Cases59.lean` covers each residue of every internal split via `Fin.cases`. Reflection about the midpoint exchanges the two possible parity classes, so the upper bound covers all assignments. `Reflection59.lean` proves the reflection for every site and prime. `Finite59.lean` combines the witness and upper bound into an equivalence for every natural length using only Lean's standard library.

`Witness59.lean` identifies the divisor definition with Mathlib primality. `Exact59.lean` transfers the entire equivalence to `Green46.IsCoveredByResidues` and evaluates the supremum in the upstream definition of `Erdos687.Y`.

## Reproduction

Use Lean 4.33.1 and Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Mathlib. From the root of that checkout, set `evidence` to the absolute path of this repository and run the following commands.

```bash
src="$evidence/research/math-fleet/workers/w106/checks/erdos687-exact59"
cert="$evidence/research/math-fleet/workers/w106/erdos687/frontier/certificates59.json"
build="$(mktemp -d)"
lake build FormalConjectures/ErdosProblems/687.lean
lake env bash "$src/check.sh" "$src" "$cert" "$build" "$build/logs"
```

The checker verifies the SHA-256 digest of the input certificate and all 45 generated sources. It compiles each module in a fresh Lean process, records the source hashes and checks the axiom reports for 17 named theorems. The CI workflow archives the generated proof text and compiler outputs.
