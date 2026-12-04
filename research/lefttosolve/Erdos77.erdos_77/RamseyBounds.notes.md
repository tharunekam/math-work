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

The separate `RamseyBounds.analysis-draft.md` preserves the pending analytic
extension. For the exact normalized sequence

`normalizedRamseyRoot k = (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))`,

the draft contains proofs of nonnegativity and the uniform interval bound `[1,4]`, including
the `k = 0` case according to Lean's real-power convention. Compactness then
gives a strictly increasing extraction converging to a limit in `[1,4]`.
The extraction theorem applies to every reindexing of the original sequence,
so every subsequence has a convergent subsubsequence. These analytic extensions
are not a verified result until a clean checker receipt covers their exact
source bytes.

## Remaining obstruction

Compactness alone does not show that two extracted limits coincide. No theorem
in this file establishes convergence of the whole normalized sequence or
identifies the conjecture's answer. A further structural estimate or regularity
argument controlling all subsequential limits is required. These bounds also
do not prove the sharp asymptotic lower bound known from probabilistic Ramsey
arguments; the present lower endpoint is deliberately the elementary value 1.

## Next integration step

The critical-graph component needs two consequences of the nonempty defining
set: the Ramsey property holds at the infimum (`Nat.sInf_mem`), and an avoiding
graph exists at every smaller order (`Nat.notMem_of_lt_sInf`). Transporting the
attained property through a vertex embedding gives the property on any finite
vertex type of at least the Ramsey number's cardinality. This will discharge
the cloning component's no-extension hypothesis at the exact critical order.

## Verification

The adjacent `RamseyBounds.command.json` and `RamseyBounds.compile.log` record
the direct pinned-toolchain run. Only a run recording exit status zero and
axiom output without `sorryAx` counts as successful. The source is compiled
with one Lean worker and warnings treated as errors. Earlier development
attempts are not acceptance receipts.

The dependency pins are recorded in `toolchain/environment.json`: Formal
Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and upstream
`618a8ba165fb9d0097808c5bf546444d1790f289`.
