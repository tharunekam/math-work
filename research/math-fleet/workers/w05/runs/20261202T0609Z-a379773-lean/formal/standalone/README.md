# Corrected A379773 tail

The file `CorrectedA379773.lean` imports the original registered statement module so that its definitions of admissibility, strict record, score, indexing and powerful number are used unchanged.

| Exported theorem | Assertion |
| --- | --- |
| `A379773.corrected_tail` | Every record integer strictly greater than 293388480000 is powerful. |
| `A379773.corrected_indexed_tail` | Every record at registered index 70 or above is powerful. The positive OEIS indexing starts one record later in the registered list, so this is positive OEIS index 69 or above. |
| `A379773.sharp_boundary_record` | 293388480000 sets a strict record. |
| `A379773.sharp_boundary_not_powerful` | 293388480000 has a prime divisor whose square does not divide it. |

Michael De Vlieger posed the original conjecture. Sudharsan Rajendiran formalized the registered definition. The divisor-count formula, fixed-exponent rearrangement and finite prefix used to identify the last exceptional record are credited to xor2k’s pull request 113447 at commit `6ff3c495df1585d5683b918829c3a394b5e7ce78`. The tail argument covers every larger integer. [OEIS A379773](https://oeis.org/A379773) · [OEIS A379772](https://oeis.org/A379772) · [Earlier finite certificate](https://github.com/lefttosolve2/open-math-agents/pull/113447)

## Reproduce

Use Lean 4.33.1 with formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its pinned Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Inside a prepared formal-conjectures Lean environment, provide the original registration as the module `OMAStatements.S_oeis_a379773`. Arrange the files below with their relative paths under the current directory and add the directory to the existing Lean search path.

```sh
lake env lean -o OMAStatements/S_oeis_a379773.olean OMAStatements/S_oeis_a379773.lean
lake env sh -c 'LEAN_PATH=".:${LEAN_PATH:-}" lean -DwarningAsError=true -o standalone/CorrectedA379773.olean standalone/CorrectedA379773.lean'
lake env sh -c 'LEAN_PATH=".:${LEAN_PATH:-}" lean -DwarningAsError=true standalone/ExpandedAudit.lean'
```

The first command compiles the original statement, including its existing declaration placeholder. The final command typechecks all four conclusions against independently restated arithmetic definitions and prints their axioms.

Run `python3 assembly/assemble.py --check` from the full modular-source directory to compare the standalone byte for byte against its recorded inputs. The assembly preserves every one of the 596 witness rows. A shared lemma replaces the repeated verification text for each individual row. Every row’s prime-table length bound, admissibility, integer value and score are recomputed by the Lean kernel.

This file proves a corrected theorem in its own namespace. The registered original conjecture states a different threshold and has a previously submitted counterexample.
