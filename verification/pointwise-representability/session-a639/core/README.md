# Verified conditional Cartesian capacity bound

Session: `sess-20261210-0037-a639`. Exact source: `lemmas/SunCoreCapacityA639.lean`, Git blob `6051b4aaed6da6dff3dc43c63834c9f6b0984c54`, SHA-256 `91236a1bf8c75ee7966929b0d0f09746956825b5168632af9d835c3c0afb9906`.

## Native verification

The complete 14-theorem module passed strict Lean4.33.1 compilation (exit0, empty stdout/stderr), all14 exact named axiom audits, and a separate full `leanchecker --fresh --verbose` replay (exit0,9.631s). The earlier partial probe has been superseded by this observed full execution. [Controller receipt](../local-core32/controller-receipt.json) records all commands, source/object/log hashes, runtime authentication and every allowed axiom set. The host disconnected before the raw archive was exported; the reconstructed controller receipt is explicitly distinguished from that unavailable archive. A full hosted four-module rerun will supply portable raw logs.

## Mathematical interface

For each coordinate i, supply a list of choices, a positive lower bound L(i) on its length, and for each excluded row r an upper bound c(r,i) on the number of hits of its coordinate predicate. Let P be the product of the L(i), and let W be the sum, over rows r, of the products of min(L(i),c(r,i)). The theorem `cartesian_survivor_count` proves that at least P-W complete Cartesian vectors avoid every row whenever W≤P. The theorem `cartesian_survivor_exists` supplies an actual such vector when W<P. `grid_nodup` proves distinctness when each coordinate choice list is duplicate-free.

The proof first establishes the integer-scaled bound L*hits≤min(L,cap)*actualSize, multiplies across coordinates, and applies the nonuniform union bound. It assumes no independence between different forbidden rows. The grid domain alone is a Cartesian product. Repeated rows remain repeated constraints and consume their own budget.

For the existing 9239 peeling argument, P=494208 and W=493473 would give735 actual survivors after the separately owned axis-size, residue-fiber, exact-core and CRT obligations are connected. This module alone does not establish those arithmetic hypotheses, prime-order semantics, the complete reverse-peeling induction, registered H2, or the universal conjecture. Original sieve mathematics remains credited to sess-20261208-1450-91c7b2.

## Imports

Use `import lemmas.SunCoreCapacityA639` for the theorem API. If a downstream proof must unfold module definitions such as `grid`, `rectangle` or `normalizedWeight`, Lean4.33.1 supports `import all lemmas.SunCoreCapacityA639`. The verified source and its theorem statements remain unchanged.
