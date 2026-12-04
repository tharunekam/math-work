# Physical symmetry proof repairs — V2

This isolated packet repairs two actual Lean 4.33.1 errors in
`PhysicalSymmetry35Review`. The corrected source remains **uncompiled**. Its 37
theorem statements, definitions, import, and axiom-print inventory are unchanged.

The actual hosted bridge V2 run `47255646826` compiled the six retained dependency
modules, failed four independent new modules, skipped two modules dependent on
the failed physical symmetry module, and produced a successful diagnostic audit
of the 53 retained declarations. The whole helper receipt correctly remained
false. This packet contains that exact 101,923-byte receipt, SHA-256
`140b2bf45054b89b6cb3cf695785d29fe5bd50a6f9818c32145935b58135214e`.

## Two proof changes

| Original failure | Repair |
|---|---|
| `reflectCell_involutive` left `(flipRow (flipRow r), c) = (r, c)` unsolved. | Expose that pair equality with `change`, then apply `congrArg` to the explicit equality `flipRow_involutive r`. |
| `reflect_budgets` left tuple components containing `!false` and `!true`. | Keep the same two rewriting facts and finish any remaining goal with `rfl`, using definitional reduction of the Boolean negations. |

`source.diff` is the complete delta. No assumptions, definitions, theorem
statements, finite constants, scope, or allowed axioms have changed.

## Scope

The source transports whole legal V-pentomino footprints, packings, covered cells,
actual holes, tile counts, hole counts, and corner budgets under transpose and row
reflection on the official 35 by 35 board. Corner order remains NW, NE, SW, SE.
The specialized packing preservation results retain `IsPacking 35 F`; the budget
equalities retain their original statements.

The prior finite geometric audit is copied under `reference/v1-*` with its
original source hash. It has not been rerun or relabeled as evidence for a new
compiler execution. Exact source comparison establishes that only the two proof
bodies changed. This packet claims no kernel acceptance, target theorem, catalog
membership, or complete CNF correspondence.

## Offline validation

```sh
python3 -B c3333-physical-symmetry-review-v2/verify_static.py --check-manifest
```

The checker verifies the exact two substitutions, unchanged 37 theorem headers,
source policy, imports, delimiters, Python/JSON syntax, dependency pins, original
finite-audit bindings, the genuine two error messages, and all manifest entries.
It does not invoke Lean, a solver, Git, or a network. A fresh pinned hosted Lean
run and actual axiom reports remain required.

The original physical source packet, all earlier hosted packets, and final
handoff remain unchanged.
