# Erdős 77: unconditional Ramsey bounds and compactness

`RamseyBounds.lean` uses the exact `SimpleGraph.diagonalRamsey` definition from
the pinned Formal Conjectures dependency. It does not import the Erdős 77
problem file or use its unknown answer declaration.

## Mathematical content

The pinned Ramsey module defines the Ramsey numbers as natural-number infima
but supplies no existence or bounding theorem. The main combinatorial lemma
therefore proves a finite Ramsey theorem directly: a graph on a finite vertex
set of size at least `2^(k+l)` has either a `k`-clique or an `l`-clique in its
complement. The proof splits the remaining vertices into a chosen vertex's
neighbors and nonneighbors, then uses nested induction on `k` and `l`.

This supplies a concrete member of the set defining `classicalRamsey k l` and
gives `classicalRamsey k l ≤ 2^(k+l)`. Specializing to the diagonal yields
`diagonalRamsey k ≤ 4^k`. An embedding cardinality argument gives the lower
bound `k ≤ diagonalRamsey k`.

The verified analytic extension uses the exact normalized sequence

`normalizedRamseyRoot k = (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))`,

and proves nonnegativity and the uniform interval bound `[1,4]`, including
the `k = 0` case according to Lean's real-power convention. Compactness then
gives a strictly increasing extraction converging to a limit in `[1,4]`.
The extraction theorem applies to every reindexing of the original sequence,
so every subsequence has a convergent subsubsequence. The separate
`RamseyBounds.analysis-draft.md` is retained only as an earlier development
snapshot; the current source and Checkpoint 3 receipt cover the complete
verified component.

## Remaining obstruction

Compactness alone does not show that two extracted limits coincide. No theorem
in this file establishes convergence of the whole normalized sequence or
identifies the conjecture's answer. A further structural estimate or regularity
argument controlling all subsequential limits is required. These bounds also
do not prove the sharp asymptotic lower bound known from probabilistic Ramsey
arguments; the present lower endpoint is deliberately the elementary value 1.

## Exact threshold interface

The second checkpoint proves two consequences of the nonempty defining set:
the Ramsey property holds at the infimum (`Nat.sInf_mem`), and an avoiding
graph exists at every smaller order (`Nat.notMem_of_lt_sInf`). Transporting the
attained property through a vertex embedding gives the property on any finite
vertex type of at least the Ramsey number's cardinality. The finite-subset
form produces a clique lying inside the supplied finite set. This discharges
the cloning component's no-extension hypothesis at the exact critical order
and supplies the common-neighborhood component's Ramsey hypothesis.

Stable public theorem names in namespace `Erdos77Bounds`:

- `classicalRamsey_attained`
- `exists_ramseyFree_of_lt`
- `classicalRamsey_property_of_card`
- `diagonalRamsey_property_of_card`
- `clique_or_compl_of_classicalRamsey_le_card`
- `exists_critical_graph`

## Verification

The frozen `RamseyBounds.Checkpoint1.lean` passed Lean 4.33.1 with
`-j1 -DwarningAsError=true` in 303.79 seconds. Its SHA-256 is
`327ea58f23d3b214904409e99081afa2c2ef7bae50c12efa03f0ae5f0b67d255`.
The receipt and clean log are stored alongside that frozen source. All four
printed theorem dependencies are exactly `propext`, `Classical.choice`, and
`Quot.sound`. That checkpoint covers the finite Ramsey induction, concrete
witness, exponential upper bound, and cardinality lower bound.

`RamseyBounds.Checkpoint2.lean` then passed the same warning-as-error check in
288.59 seconds, including the exact threshold interface above. Its SHA-256 is
`3ea190376226d854965cf7d190d0671df08bda7fabf8e07b676463da0bc515ee`.
All nine printed theorem dependencies again contain exactly the three standard
axioms. The frozen log and receipt accompany the source. The verified module
is also available for development imports at
`/tmp/oma-82b69a118bf2-ramsey/RamseyBounds.olean`; this output is left unchanged
while the analytic extension is checked in a separate output directory.

`RamseyBounds.Checkpoint3.lean`, byte-identical to the complete current source,
passed `-j1 -DwarningAsError=true` with exit status zero in 91.17 seconds.
Its SHA-256 is
`355fa2e3893b64436b071f82b222f5b50ab000afcf47703f6ed3fbc2894353f1`.
This 230-line checkpoint includes all exact Ramsey specifications and the
analytic compactness statements. All thirteen printed theorem dependencies
contain exactly `propext`, `Classical.choice`, and `Quot.sound`. A static scan
found no `sorry`, `admit`, custom `axiom`, or `native_decide` tokens in the source.
The full verified development module is at
`/tmp/oma-82b69a118bf2-ramsey-full/RamseyBounds.olean`.

The adjacent `RamseyBounds.command.json` and `RamseyBounds.compile.log` record
the direct pinned-toolchain run. Only a run recording exit status zero and
axiom output without `sorryAx` counts as successful. The source is compiled
with one Lean worker and warnings treated as errors. Earlier development
attempts are not acceptance receipts.

The dependency pins are recorded in `toolchain/environment.json`: Formal
Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and upstream
`618a8ba165fb9d0097808c5bf546444d1790f289`.
