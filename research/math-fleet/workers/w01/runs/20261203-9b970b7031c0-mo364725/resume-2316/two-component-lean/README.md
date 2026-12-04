# Two-component finite incidence theorem

The public theorem `W01MO364725.TwoComponent.finite_classification` in `Main.lean` classifies all twelve-bit support masks whose absolute pair determinants have gcd one and omit one. For these masks, the rational span of genuine, support-compatible tetrahedron rows contains every supported integral relation among the physical two-vectors if and only if the mask is 1930. An integral vector outside a rational span witnesses a rational rank failure. Clearing denominators reduces arbitrary rational relations to integral relations.

| Kernel-checked quantity | Value |
| --- | --- |
| Nonzero signed face types up to overall sign | 12 |
| Masks | 4,096 |
| Assignments to the six tetrahedron edges | 15,625 |
| Sorted signed four-face records in the coverage table | 257 |
| Primitive supports with no unit pair | 333 |
| Excluded masks with an integer annihilator and a separated physical relation | 332 |
| Distinct annihilator weights and distinct separated relations used | 58 and 53 |
| Nonzero relation classes for the unique support, up to sign | 4 |

The five labels are zero and the two signed coordinate units. Edges are in the order ab, ac, ad, bc, bd, cd. A face vector in `DuoBase.face` is the label on the first edge minus the label on the second plus the label on the third. The tetrahedron uses omitted-vertex signs +, −, +, −. `fits` tests every entry in the four-face record, including opposite entries which later cancel. `TypeAudit.lean` proves that the twelve types are exactly the nonzero sign-normalized integer vectors of ℓ¹ norm at most three and that every actual oriented tetrahedron has physical sum zero.

`Certificates.lean` verifies the eligible masks and the compressed obstruction table. `Semantics.lean` promotes a checked integer weight to a rational linear functional. `Classification.lean` proves that each excluded mask has a supported physical-kernel vector outside the rational span of all its legal tetrahedron boundaries. Index hints in `Hints.lean` are checked against all six edge choices in the five `Cover` modules. Python discovers hints and has no role in Lean's proof checking.

The surviving support uses A=(2,0), B=(0,2), C=(1,2), D=(1,−2), E=(2,1), F=(2,−1). The four rows are C+D−A, C−D−2B, E−F−B and E+F−2A. `Survivor.lean` proves their rational independence and writes every rational solution of the two physical coordinate equations as an explicit combination of these rows. `Main.lean` identifies all actual survivor rows up to sign and realizes each of the four by a concrete six-edge assignment. The four theorems in `Necessary.lean` show that any chosen subfamily of legal tetrahedra whose span contains one of the four rows must itself contain an actual representative of that class up to sign.

## Replay

The checker used Lean 4.33.1, Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a project with this Mathlib revision and prebuilt dependencies, run the following command with the absolute path of this packet.

```sh
lake env bash /absolute/path/to/two-component-lean/replay.sh --project
```

The worker used `build.sh` and `run-lean.sh` with the shared runtime lock. The private checker outputs go in the packet directory. `modules.txt` lists the dependency order. Each module has a final log and exit code recorded in `checks.json`. `kernel.log` concatenates the successful module logs, and `Axioms.log` lists the dependencies of every public theorem. The private helpers also have axiom reports in their defining modules. All reported axioms belong to propext, Classical.choice and Quot.sound. The Python generators can be replayed with Python 3, SymPy and `python check-generation.py`.

The finite theorem applies to the two-component pivot case. The original problem mo-364725 remains open. This packet is a research lemma independently kernel-checked against Mathlib. The separate catalog submission checker was not run.
