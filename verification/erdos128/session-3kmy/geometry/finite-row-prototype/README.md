# Finite-link row prototype

This is an **uncompiled local mathematical prototype** bound to source commit
`411383407e561f496c539e034d7542f10d30d556`, tree
`a0b90431c2d1374cdb21fc1510a58064c754904c`. It does not change the active
`HeavyMesh.lean`, the geometry manifest, any Git ref, or a verification gate.

## Concrete sample

The first row of `out878.map (List.cons 29)` is
`[29,0,68,73,5,9,57,58,59,72]`. Its original assignment is cell `436`, whose
archived vector is `[0,5,9,29,57,58,59,68,72,73]`. The explicit column witnesses,
in row order, are `[3,0,7,9,1,2,4,5,6,8]`. The direction is
`archived 436 (columns i) = row i`.

`FiniteLinksPrototype3kmy.lean` contains a candidate proof of this row and the
next three rows, which together form the entire child `out858` after the outer
prefix `29 :: 0 ::`. Their original assignment sequence is `[436,437,492,493]`.
There are four archive equalities and forty explicit column witnesses.

Each archive equality is a separate opaque theorem, for example:

```lean
private theorem archived436_eq :
    archived (436 : Fin 1006) =
      (![0,5,9,29,57,58,59,68,72,73] : X → U) := by
  rfl
```

The membership proof rewrites this equality before splitting the ten column
cases. Each residual equality compares entries of two ten-entry literal vectors.
It does not ask a Boolean membership decision to repeatedly normalize the
1006-cell archive. The separate `child858_rows` equality normalizes only routing
definitions; it contains no archive lookup.

## Generic composition

`members_of_columns` turns the explicit column equations into membership in
`List.ofFn (archived k)`. `links_cons_of_members` converts one such row certificate
and a tail certificate into the unchanged recursive Boolean `links` predicate.
`links_append` composes consecutive row blocks. `links_map_cons` adds one common
fan apex from an explicit premise that this apex occurs in every selected cell.
These are ordinary generic mathematical lemmas with all their premises visible.

The first 186-row branch splits into `out858`, `out860`, `out862`, `out863`, and
`out865`, with respectively 4, 4, 81, 24, and 73 rows. The prototype includes the
exact structural append identity and the exact original key slices. Its final
`branch878_from_remaining_children` theorem explicitly assumes the other four
child certificates, totaling 182 rows. It is an assembly helper, **not a completed
186-row certificate** and not a replacement for the original unconditional
`linked` theorem.

## Data binding and regeneration

`prepare_prototype.py` reads the immutable commit with `git show`, checks all 58
geometry source byte/SHA256/Git-blob bindings against its manifest, and uses the
previously bound closed-grammar routing parser. It rejects changed `output`,
`links`, archive lookup, index types, undeclared routing syntax, forward or cyclic
children, non-permutation assignments, and inconsistent column witnesses. It
reconstructs all 885 fan nodes and records all 186 row/cell/column matches in
`first186-witness-data.json`. These checks are finite-data sanity checks, not Lean
proofs. No Lean executable is invoked by the script.

Run from this directory:

```sh
python3 -I prepare_prototype.py \
  --repository /workspace/scratch/40f6322d81f9/math-work \
  --parser /workspace/scratch/40f6322d81f9/routing-data-draft/check_routing_data.py
```

The source bindings, generated hashes, exact first row, child partition, remaining
premises, and generator plan are in `prototype-review.json`.

## Remaining validation and possible extension

Actual Lean elaboration, strict compilation, independent kernel replay, recursive
axiom inspection, and resource measurements remain required. In particular, the
cost of each archive equality and the combined routing equality must be measured;
this draft makes no resource-success claim.

If the exact chunk-prefix diagnostic warrants this approach, emit the same
cell-equality/column-witness block for each additional row, compose rows within a
small child, and then use the structural append identity. The final source must
retain the existing `assignments`, unconditional `linked` type, `topSpan`, and
`heavy_mesh` endpoint.

Separate modules are optional and require a deliberate source-manifest change.
Per-row facts need `ArchivedMesh` and `RouterFinal`; a routing equality needs the
module that declares its relevant `outNNN`. The sample imports `FaceLayer8Part00`
for the parent identity, while `out858` itself is already declared in
`FaceLayer7Part00`. No child module may import `HeavyMesh` if `HeavyMesh` will later
import that child. Existing generated face modules include cover proofs as well
as output data, so their import footprint remains and must not be assumed small.
