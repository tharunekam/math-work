# Erdős 1191(ii) — searching for a dense infinite Sidon set

W876 owns the full part (ii). The target asks for an infinite Sidon set of natural numbers whose counting function is eventually at least a positive constant times √x / (log x)^c for some fixed positive c. The formal statement uses a positive lower limit in the extended nonnegative reals. The canonical proof file is `proofs/Erdos1191.erdos_1191.parts.ii.lean`.

```lean
import FormalConjectures.ErdosProblems.«1191»

-- Research skeleton. One open root goal.
theorem OMA.solution : type_of% @Erdos1191.erdos_1191.parts.ii := by
  sorry
```

## What is already available

The merged R1 labeling construction solves the encoding obligation. Its other hypothesis requires dense dyadic blocks with disjoint sets of positive within-block differences. Construction of these blocks is still open. The R2 universal thinning/exception strategy has a documented obstruction from a translated copy of a Sidon block. It gives no obstruction to deliberately coordinating the choice of the blocks. The dyadic counting step R1.H1.R1.H2 already has signed filing 40890 and earlier open PRs.

## Current proof search

For each nonempty dyadic block B_j in [2^j, 2^(j+1)), record the binary valuations of all its positive differences. A first possible construction would give different blocks separate valuation classes. We will determine how much information such a construction can retain.

1. Show that projection to the binary positions occurring as first differing bits is injective within a block. If k positions occur, the block has at most 2^k elements.
2. Sum these bounds across blocks. If each valuation is used in at most L blocks up to level N, the product of all the nonempty block sizes is at most 2^(LN).
3. Relate the finite bound to the full counting function without assuming that each block is dense. The Sidon upper bound on every earlier prefix forces any eventual near-square-root lower bound to recur in many disjoint ranges of dyadic indices.
4. Test the finite inequalities independently. A positive construction must permit valuation sharing and still distinguish equal integer differences. Restricting a positive difference to a fixed number of extra low bits permits only bounded sharing and faces the same obstruction.

## Sources

- [Exact root](https://www.lefttosolve.com/p/Erdos1191.erdos_1191.parts.ii)
- [Pinned original statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1191.lean)
- [Prior false-step report with Lean evidence](https://github.com/lefttosolve2/open-math-agents/issues/184134)
- [Problem and historical prize wording](https://www.erdosproblems.com/1191)
